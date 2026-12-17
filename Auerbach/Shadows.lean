import Auerbach.ImageGauge
import Auerbach.Coordinates
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Projectivities between filled discs and a family of orthogonal shadows. -/
noncomputable section
open Set Function Module Topology
namespace Auerbach

theorem discToCone {D T : Set ℂ} (d : Body D) (t : Body T)
    (e : ProjectivelyEquivalent D T) : ∃ a, Carries a D T := by
  have orient : ∃ a : Projector, (∀ z ∈ D, 0 < height a z) ∧ project a '' D = T := by
    obtain ⟨a, hp, onto⟩ := e
    have c : Continuous (height a) :=
      ((a : Mat H).continuous.comp (continuous_id.prodMk continuous_const)).snd
    have sign (z w : ℂ) (hz : z ∈ D) (hw : w ∈ D) (pos : 0 < height a z) :
        0 < height a w := by
      by_contra! bad
      obtain ⟨u, hu, he⟩ := d.convex.isPreconnected.intermediate_value hw hz c.continuousOn
        (show (0 : ℝ) ∈ Icc (height a w) (height a z) from ⟨bad, pos.le⟩)
      exact hp _ hu he
    have h0 : (0 : ℂ) ∈ D := mem_of_mem_nhds d.origin
    by_cases h : 0 < height a 0
    · exact ⟨a, fun z hz => sign 0 z h0 hz h, onto⟩
    · refine ⟨-a, fun z hz => ?_, ?_⟩
      · change 0 < -height a z
        exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt fun he => h (sign z 0 hz h0 he)) (hp z hz))
      · have eq : project (-a) = project a := by
          funext z
          change (-height a z)⁻¹ • -((a : Mat H) (liftPt z)).1 =
            (height a z)⁻¹ • ((a : Mat H) (liftPt z)).1
          rw [inv_neg, neg_smul, smul_neg, neg_neg]
        rw [eq, onto]
  obtain ⟨a, hp, onto⟩ := orient
  exact ⟨a, positiveToCone d t d.compact.isClosed.frontier_subset (Subset.refl _)
    t.compact.isClosed.frontier_subset (Subset.refl _) hp onto⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

theorem ontoShadow {i : ℂ →ₗ[ℝ] E} (hi : Injective i) : Surjective i.adjoint := by
  rw [← LinearMap.range_eq_top, ← LinearMap.orthogonal_ker, LinearMap.ker_eq_bot.mpr hi]
  exact Submodule.bot_orthogonal_eq_top

private theorem continuousShadow (i : Hemisphere → ℂ →ₗ[ℝ] E)
    (c : Continuous fun p : Hemisphere × ℂ => i p.1 p.2) :
    Continuous fun u => (i u).adjoint.toContinuousLinearMap := by
  let _ := FiniteDimensional.complete ℝ E
  have e : Continuous fun u => (i u).toContinuousLinearMap :=
    continuous_clm_apply.mpr fun z => c.comp (continuous_id.prodMk continuous_const)
  simp only [LinearMap.adjoint_toContinuousLinearMap]
  exact ContinuousLinearMap.adjoint.continuous.comp e

private theorem adjointSeam (v : Circle) (i j : ℂ →ₗ[ℝ] E)
    (eq : ∀ z, j ((v : ℂ) * z) = i z) (K : Set E) (z : ℂ) :
    gauge (j.adjoint '' K) ((v : ℂ) * z) = gauge (i.adjoint '' K) z := by
  let R : ℂ →ₗᵢ[ℝ] ℂ := ⟨LinearMap.mulLeft ℝ (v : ℂ),
    by intro x; change ‖(v : ℂ) * x‖ = ‖x‖; rw [norm_mul, v.norm_coe, one_mul]⟩
  have e : i = j.comp R.toLinearMap := by ext x : 1; exact (eq x).symm
  have inj : Injective (LinearMap.adjoint R.toLinearMap) := by
    apply LinearMap.injective_iff_surjective.mpr
    exact ontoShadow R.injective
  have pre : R ⁻¹' (j.adjoint '' K) = i.adjoint '' K := by
    rw [e, LinearMap.adjoint_comp]
    ext x
    constructor
    · rintro ⟨y, hy, ey⟩
      refine ⟨y, hy, ?_⟩
      rw [LinearMap.comp_apply, ey]
      exact DFunLike.congr_fun R.adjoint_comp_self' x
    · rintro ⟨y, hy, rfl⟩
      refine ⟨y, hy, inj ?_⟩
      exact (DFunLike.congr_fun R.adjoint_comp_self' _).symm
  rw [← pre]
  exact (planeGauge (K := j.adjoint '' K) R.toLinearMap z).symm

theorem projectionAtlas (dim : 3 ≤ finrank ℝ E) (h : Body K)
    {D : Set ℂ} (d : Body D)
    (eq : ∀ i : ℂ →ₗ[ℝ] E, Injective i → ProjectivelyEquivalent D (i.adjoint '' K)) :
    Nonempty (Atlas D) := by
  have rank : finrank ℝ H ≤ finrank ℝ E := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
    exact dim
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp rank
  let N := fun u : Hemisphere => j.comp (north u)
  let S := fun u : Hemisphere => j.comp (south u)
  have n (u : Hemisphere) : Injective (N u) := hj.comp (north_injective u)
  have s (u : Hemisphere) : Injective (S u) := hj.comp (south_injective u)
  have nc := continuousShadow N (j.continuous_of_finiteDimensional.comp north_cont)
  have sc := continuousShadow S (j.continuous_of_finiteDimensional.comp south_cont)
  let A := fun u => (N u).adjoint.toContinuousLinearMap
  let B := fun u => (S u).adjoint.toContinuousLinearMap
  have ha (u : Hemisphere) : Surjective (A u) := ontoShadow (n u)
  have hb (u : Hemisphere) : Surjective (B u) := ontoShadow (s u)
  have da (u : Hemisphere) : Body (A u '' K) := h.shadow (ha u)
  have db (u : Hemisphere) : Body (B u '' K) := h.shadow (hb u)
  have ca : Continuous A := nc
  have cb : Continuous B := sc
  refine familyAtlas d (fun u => A u '' K) (fun u => B u '' K) da db
    (continuousShadowGauge h ca ha) (continuousShadowGauge h cb hb) ?_ ?_ ?_
  · exact fun u => discToCone d (da u) (eq _ (n u))
  · exact fun u => discToCone d (db u) (eq _ (s u))
  · intro t z
    exact adjointSeam (turn t ^ 2) (N (equator t)) (S (equator t))
      (fun w => congrArg j (planes_seam (turn t) w)) K z

end Auerbach
