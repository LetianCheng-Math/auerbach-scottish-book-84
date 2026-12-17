import Auerbach.Shadows
import Auerbach.Projections

/-! The projection assertion of the main theorem. -/
noncomputable section
open Set Function Module Metric Topology
namespace Auerbach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

/-- For each pair of two-planes there are coordinates in which the entire
orthogonal images of K are projectively equivalent. -/
def EquivalentProjections (K : Set E) : Prop :=
  ∀ P Q : Submodule ℝ E, finrank ℝ P = 2 → finrank ℝ Q = 2 →
    ∃ (e : P ≃ₗ[ℝ] ℂ) (f : Q ≃ₗ[ℝ] ℂ),
      ProjectivelyEquivalent (e '' (P.orthogonalProjectionOnto '' K))
        (f '' (Q.orthogonalProjectionOnto '' K))

private theorem shadowCoordinates {i : ℂ →ₗ[ℝ] E} (hi : Injective i) :
    ∃ e : i.range ≃ₗ[ℝ] ℂ, ∀ y : E, i.adjoint y = e (i.range.orthogonalProjectionOnto y) := by
  let T := i.adjoint.comp i.range.subtype
  have eq (y : E) : i.adjoint y = T (i.range.orthogonalProjectionOnto y) := by
    have m := Submodule.sub_starProjection_mem_orthogonal (K := i.range) y
    rw [LinearMap.orthogonal_range, LinearMap.mem_ker, map_sub, sub_eq_zero] at m
    exact m
  have onto : Surjective T := by
    intro z
    obtain ⟨y, rfl⟩ := ontoShadow hi z
    exact ⟨_, (eq y).symm⟩
  have inj : Injective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearMap.finrank_range_of_inj hi)).mpr onto
  exact ⟨LinearEquiv.ofBijective T ⟨inj, onto⟩, eq⟩

private theorem shadowChange (o : E) (P : Submodule ℝ E) (e f : P ≃ₗ[ℝ] ℂ) :
    ∃ a : ℂ ≃ᵃ[ℝ] ℂ, a '' (e '' (P.orthogonalProjectionOnto '' K)) =
      f '' (P.orthogonalProjectionOnto '' ((fun x => o + x) ⁻¹' K)) := by
  let L := P.orthogonalProjectionOnto
  let a := (e.symm.trans f).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ ℂ (-f (L o)))
  have eq (x : E) : a (e (L x)) = f (L (-o + x)) := by
    change -f (L o) + f (e.symm (e (L x))) = _
    rw [e.symm_apply_apply, map_add, map_neg, map_add, map_neg]
  refine ⟨a, ?_⟩
  simp only [image_image]
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨-o + x, by simpa using hx, (eq x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨o + x, hx, ?_⟩
    simpa only [neg_add_cancel_left, L] using eq (o + x)

omit [FiniteDimensional ℝ E] in
private theorem ellipticShadow {P : Submodule ℝ E} (e : P ≃ₗᵢ[ℝ] ℂ) {D : Set P}
    (h : Ellipsoid (e '' D)) : Ellipsoid D := by
  obtain ⟨f, b, s⟩ := h
  let a := e.toLinearEquiv.toAffineEquiv
  have front : frontier (e '' D) = e '' frontier D :=
    (e.toHomeomorph.image_frontier D).symm
  rw [front] at s
  refine ⟨(a.trans f).trans a.symm, ?_, ?_⟩
  · change D = (fun x => e.symm (f (e x))) '' closedBall 0 1
    rw [← image_image, ← image_image (⇑f) (⇑e), e.image_closedBall, map_zero, ← b]
    exact (e.toEquiv.symm_image_image D).symm
  · change frontier D = (fun x => e.symm (f (e x))) '' sphere 0 1
    rw [← image_image, ← image_image (⇑f) (⇑e), e.image_sphere, map_zero, ← s]
    exact (e.toEquiv.symm_image_image (frontier D)).symm

theorem ellipsoidOfProjectiveProjections (dim : 3 ≤ finrank ℝ E) (compact : IsCompact K)
    (convex : Convex ℝ K) (inside : (interior K).Nonempty) (same : EquivalentProjections K) :
    Ellipsoid K := by
  obtain ⟨o, ho⟩ := inside
  let A := Homeomorph.addLeft o
  let C := A ⁻¹' K
  have h : Body C := by
    refine ⟨A.isCompact_preimage.mpr compact, convex.translate_preimage_right _, ?_⟩
    rw [← mem_interior_iff_mem_nhds, ← A.preimage_interior]
    change o + 0 ∈ interior K
    rwa [add_zero]
  have ell : Ellipsoid C := by
    apply ellipsoidOfEllipticProjections (by omega) h.compact
      ⟨0, mem_of_mem_nhds h.origin⟩ h.convex
    intro P hp
    let e := (stdOrthonormalBasis ℝ P).equiv (stdOrthonormalBasis ℝ ℂ)
      (finCongr (hp.trans Complex.finrank_real_complex.symm))
    apply ellipticShadow e
    let B := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
      P.orthogonalProjectionOnto.toContinuousLinearMap
    have onto : Surjective B := by
      intro z
      refine ⟨(e.symm z : P), ?_⟩
      change e (P.orthogonalProjectionOnto (e.symm z : P)) = z
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply]
    have d : Body (e '' (P.orthogonalProjectionOnto '' C)) := by
      rw [image_image]
      exact h.shadow onto
    suffices Nonempty (Atlas (e '' (P.orthogonalProjectionOnto '' C))) from
      this.elim fun a => a.ellipse
    apply projectionAtlas dim h d
    intro i hi
    obtain ⟨f, hf⟩ := shadowCoordinates hi
    obtain ⟨u, v, eq⟩ := same P i.range hp
      ((LinearMap.finrank_range_of_inj hi).trans Complex.finrank_real_complex)
    obtain ⟨a, ha⟩ := shadowChange (K := K) o P u e.toLinearEquiv
    obtain ⟨b, hb⟩ := shadowChange (K := K) o i.range v f
    have q := eq.change a b
    rw [ha, hb, image_image, image_image] at q
    rw [show (⇑i.adjoint) = fun y => f (i.range.orthogonalProjectionOnto y) from funext hf]
    rw [image_image]
    exact q
  obtain ⟨f, ball, sph⟩ := ell
  refine ⟨f.trans (AffineEquiv.constVAdd ℝ E o), ?_, ?_⟩
  · rw [AffineEquiv.coe_trans, image_comp, ← ball]
    exact (A.surjective.image_preimage K).symm
  · rw [AffineEquiv.coe_trans, image_comp, ← sph, ← A.preimage_frontier]
    exact (A.surjective.image_preimage (frontier K)).symm

end Auerbach
