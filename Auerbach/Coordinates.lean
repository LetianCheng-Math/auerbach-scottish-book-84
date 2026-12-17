import Auerbach.ScottishBook

/-! Change of affine coordinates and a nonvacuity check for the section hypothesis. -/
noncomputable section
open Set Function Module Metric
namespace Auerbach

theorem ProjectivelyEquivalent.trans {D S T : Set ℂ}
    (h : ProjectivelyEquivalent D S) (k : ProjectivelyEquivalent S T) :
    ProjectivelyEquivalent D T := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := k
  refine ⟨b * a, ?_, ?_⟩
  · intro z hz
    change ((b : Mat H) ((a : Mat H) (liftPt z))).2 ≠ 0
    rw [scaled_lift a (ha z hz), map_smul]
    exact mul_ne_zero (ha z hz) (hb _ (mem_image_of_mem _ hz))
  · rw [image_image]
    exact image_congr fun z hz => project_mul b a (ha z hz)

theorem ProjectivelyEquivalent.affine (f : ℂ ≃ᵃ[ℝ] ℂ) (S : Set ℂ) :
    ProjectivelyEquivalent S (f '' S) := by
  let p := LinearMap.snd ℝ ℂ ℝ
  let m : Mat H := (((f.linear.toLinearMap.comp (LinearMap.fst ℝ ℂ ℝ)) +
      p.smulRight (f 0)).prod p).toContinuousLinearMap
  have inj : Injective m := by
    intro z w e
    have ht : z.2 = w.2 := by have s := congrArg Prod.snd e; exact s
    have eq : f.linear z.1 + z.2 • f 0 = f.linear w.1 + w.2 • f 0 := congrArg Prod.fst e
    rw [ht] at eq
    exact Prod.ext (f.linear.injective (add_right_cancel eq)) ht
  have bij : Bijective m :=
    ⟨inj, (LinearMap.injective_iff_surjective (f := m.toLinearMap)).mp inj⟩
  refine ⟨(ContinuousLinearMap.isUnit_iff_bijective.mpr bij).unit,
    fun _ _ => one_ne_zero, image_congr fun z _ => ?_⟩
  change (1 : ℝ)⁻¹ • (f.linear z + (1 : ℝ) • f 0) = f z
  rw [inv_one, one_smul, one_smul]
  simpa only [vadd_eq_add, add_zero] using (f.map_vadd 0 z).symm

theorem ProjectivelyEquivalent.change {D T : Set ℂ} (h : ProjectivelyEquivalent D T)
    (f g : ℂ ≃ᵃ[ℝ] ℂ) : ProjectivelyEquivalent (f '' D) (g '' T) := by
  have b := ProjectivelyEquivalent.affine f.symm (f '' D)
  simp only [image_image, f.symm_apply_apply, image_id'] at b
  exact b.trans (h.trans (.affine g T))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

omit [FiniteDimensional ℝ E] in
/-- It suffices to exhibit equivalence in one pair of coordinate systems per pair of planes. -/
theorem equivalentSectionsOfPlanes (o : E)
    (same : ∀ P Q : Submodule ℝ E, finrank ℝ P = 2 → finrank ℝ Q = 2 →
      ∃ (e : P ≃ₗ[ℝ] ℂ) (f : Q ≃ₗ[ℝ] ℂ),
        ProjectivelyEquivalent (e '' {x : P | o + (x : E) ∈ frontier K})
          (f '' {y : Q | o + (y : E) ∈ frontier K})) : EquivalentSections K o := by
  intro i j hi hj
  obtain ⟨e, f, h⟩ := same i.range j.range
    ((LinearMap.finrank_range_of_inj hi).trans Complex.finrank_real_complex)
    ((LinearMap.finrank_range_of_inj hj).trans Complex.finrank_real_complex)
  have eq (k : ℂ →ₗ[ℝ] E) (hk : Injective k) (g : k.range ≃ₗ[ℝ] ℂ) :
      ((LinearEquiv.ofInjective k hk).trans g).symm.toAffineEquiv ''
        (g '' {x : k.range | o + (x : E) ∈ frontier K}) =
        {z | o + k z ∈ frontier K} := by
    rw [image_image]
    let a := LinearEquiv.ofInjective k hk
    change (fun x => a.symm (g.symm (g x))) '' _ = _
    simp only [g.symm_apply_apply]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change o + (a (a.symm x) : E) ∈ frontier K
      rwa [a.apply_symm_apply]
    · exact fun hz => ⟨a z, hz, a.symm_apply_apply z⟩
  rw [← eq i hi e, ← eq j hj f]
  exact h.change _ _

theorem ballSections : EquivalentSections (closedBall (0 : E) 1) 0 := by
  apply equivalentSectionsOfPlanes
  intro P Q hp hq
  have frame (R : Submodule ℝ E) (d : finrank ℝ R = 2) :
      ∃ e : R ≃ₗ[ℝ] ℂ, e '' {x : R | (0 : E) + (x : E) ∈ frontier (closedBall (0 : E) 1)} =
        sphere 0 1 := by
    let e := (stdOrthonormalBasis ℝ R).equiv (stdOrthonormalBasis ℝ ℂ)
      (finCongr (d.trans Complex.finrank_real_complex.symm))
    refine ⟨e.toLinearEquiv, ?_⟩
    rw [frontier_closedBall _ one_ne_zero, show {x : R | (0 : E) + (x : E) ∈ sphere 0 1} =
      sphere (0 : R) 1 by ext; simp]
    change e '' sphere 0 1 = sphere 0 1
    rw [e.image_sphere, map_zero]
  obtain ⟨e, he⟩ := frame P hp
  obtain ⟨f, hf⟩ := frame Q hq
  refine ⟨e, f, ?_⟩
  rw [he, hf]
  simpa using ProjectivelyEquivalent.affine (AffineEquiv.refl ℝ ℂ) (sphere 0 1)

end Auerbach
