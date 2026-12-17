import Auerbach.Planes
import Auerbach.Boundary

/-! Scottish Book Problem 84. Planes through o are parametrized by o + i z
where i is any injective real linear map from the coordinate plane ℂ. -/
noncomputable section
open Set Function Module Metric Topology
namespace Auerbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

/-- The family of plane boundary sections is projectively equivalent.
The real homogeneous 3 by 3 matrix is allowed to depend on both planes. -/
def EquivalentSections (K : Set E) (o : E) : Prop :=
  ∀ i j : ℂ →ₗ[ℝ] E, Injective i → Injective j →
    ProjectivelyEquivalent {z | o + i z ∈ frontier K} {z | o + j z ∈ frontier K}

private theorem centredSections (dim : 3 ≤ finrank ℝ E) (h : Body K)
    (same : ∀ i j : ℂ →ₗ[ℝ] E, Injective i → Injective j →
      ProjectivelyEquivalent (frontier (i ⁻¹' K)) (frontier (j ⁻¹' K))) : Ellipsoid K := by
  apply ellipsoidOfConicSections h (by omega)
  intro P d
  let e := LinearEquiv.ofFinrankEq ℂ P (R := ℝ) (Complex.finrank_real_complex.trans d.symm)
  let i := P.subtype.comp e.toLinearMap
  have hi : Injective i := Subtype.val_injective.comp e.injective
  obtain ⟨a⟩ := sectionAtlas dim h (h.plane hi) (fun j hj =>
    boundaryToCone (h.plane hi) (h.plane hj) (same i j hi hj))
  obtain ⟨f⟩ := a.frames
  obtain ⟨Q, L, equation⟩ := f.equation
  let B := e.symm.toLinearMap.comp P.orthogonalProjectionOnto.toLinearMap
  refine ⟨Q.comp B, L.comp B, fun z hz hb => equation (B z) ?_⟩
  rw [planeFrontier h hi]
  have proj : P.orthogonalProjectionOnto z = ⟨z,hz⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z,hz⟩
  change (e (e.symm (P.orthogonalProjectionOnto z)) : E) ∈ frontier K
  rw [e.apply_symm_apply, proj]
  exact hb

/-- The unmarked section theorem in every finite dimension at least three. -/
theorem ellipsoidOfProjectiveSections (dim : 3 ≤ finrank ℝ E) (compact : IsCompact K)
    (convex : Convex ℝ K) (o : E) (inside : o ∈ interior K)
    (same : EquivalentSections K o) : Ellipsoid K := by
  let A := Homeomorph.addLeft o
  have h : Body (A ⁻¹' K) := by
    refine ⟨A.isCompact_preimage.mpr compact, convex.translate_preimage_right _, ?_⟩
    rw [← mem_interior_iff_mem_nhds, ← A.preimage_interior]
    change o + 0 ∈ interior K
    rwa [add_zero]
  have eq (i : ℂ →ₗ[ℝ] E) (hi : Injective i) :
      frontier (i ⁻¹' (A ⁻¹' K)) = {z | o + i z ∈ frontier K} := by
    ext z
    rw [planeFrontier h hi, ← A.preimage_frontier]
    rfl
  obtain ⟨f, ball, sph⟩ := centredSections dim h (by
    intro i j hi hj
    rw [eq i hi, eq j hj]
    exact same i j hi hj)
  refine ⟨f.trans (AffineEquiv.constVAdd ℝ E o), ?_, ?_⟩
  · rw [AffineEquiv.coe_trans, image_comp, ← ball]
    exact (A.surjective.image_preimage K).symm
  · rw [AffineEquiv.coe_trans, image_comp, ← sph, ← A.preimage_frontier]
    exact (A.surjective.image_preimage (frontier K)).symm

/-- Auerbach's Scottish Book Problem 84 in real three-space, with the
projectivity written out and only the boundary curves in the hypothesis. -/
theorem scottish_book_84 (K : Set (EuclideanSpace ℝ (Fin 3))) (o : EuclideanSpace ℝ (Fin 3))
    (convex : Convex ℝ K) (compact : IsCompact K) (inside : o ∈ interior K)
    (same : ∀ i j : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3), Injective i → Injective j →
      ∃ a : (H →L[ℝ] H)ˣ, (∀ z, o + i z ∈ frontier K → height a z ≠ 0) ∧
        project a '' {z | o + i z ∈ frontier K} = {z | o + j z ∈ frontier K}) :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3),
      frontier K = f '' sphere 0 1 := by
  obtain ⟨f, _, hf⟩ := ellipsoidOfProjectiveSections (by simp) compact convex o inside same
  exact ⟨f, hf⟩

end Auerbach
