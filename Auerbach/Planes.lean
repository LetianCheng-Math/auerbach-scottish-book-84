import Auerbach.Family

/-! A pair of explicit families of two-planes. Their frame change on the
equator winds twice. The choice of a Euclidean scale in each plane is irrelevant. -/
noncomputable section
open Set Function Module Topology
open scoped ComplexConjugate
namespace Auerbach

def north (a : ℂ) : ℂ →ₗ[ℝ] H :=
  (LinearMap.id - (LinearMap.mulLeft ℝ (conj a ^ 2)).comp Complex.conjAe.toLinearMap).prod
    (Complex.reLm.comp (LinearMap.mulLeft ℝ a))

def south (a : ℂ) : ℂ →ₗ[ℝ] H :=
  ((-(LinearMap.fst ℝ ℂ ℝ)).prod (LinearMap.snd ℝ ℂ ℝ)).comp
    ((north a).comp Complex.conjAe.toLinearMap)

theorem north_eq (a z : ℂ) : north a z = (z - conj a ^ 2 * conj z, (a * z).re) := rfl
theorem south_eq (a z : ℂ) :
    south a z = (-(north a (conj z)).1, (north a (conj z)).2) := rfl

theorem north_injective (a : ℂ) : Injective (north a) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  rw [north_eq] at hz
  have e : z - conj a ^ 2 * conj z = 0 := congrArg Prod.fst hz
  have h : (a * z).re = 0 := congrArg Prod.snd hz
  have k := Complex.add_conj (a * z)
  rw [h, mul_zero, Complex.ofReal_zero, map_mul] at k
  have q : ((1 : ℂ) + ↑(Complex.normSq a)) * z = 0 := by
    rw [← Complex.mul_conj]
    linear_combination e + conj a * k
  have ne : (1 : ℂ) + ↑(Complex.normSq a) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg a)).ne'
  exact (mul_eq_zero.mp q).resolve_left ne

theorem south_injective (a : ℂ) : Injective (south a) := by
  intro z w e
  rw [south_eq, south_eq] at e
  have h := Prod.mk.inj e
  exact Complex.conjAe.injective (north_injective a (Prod.ext (neg_injective h.1) h.2))

theorem planes_seam (v : Circle) (z : ℂ) :
    south v (((v ^ 2 : Circle) : ℂ) * z) = north v z := by
  let a := (v : ℂ)
  have k : a * conj a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show ‖a‖ = 1 from v.norm_coe]
    simp
  have h : a * conj (a ^ 2 * z) = conj (a * z) := by
    rw [map_mul, map_mul, map_pow]
    linear_combination conj a * conj z * k
  rw [Circle.coe_pow, south_eq, north_eq, north_eq]
  change (-(conj (a ^ 2 * z) - conj a ^ 2 * conj (conj (a ^ 2 * z))),
    (a * conj (a ^ 2 * z)).re) = (z - conj a ^ 2 * conj z, (a * z).re)
  rw [h, Complex.conj_re, starRingEnd_self_apply, map_mul, map_pow]
  apply Prod.ext
  · dsimp only
    linear_combination (a * conj a + 1) * z * k
  · rfl

theorem north_cont : Continuous fun p : Hemisphere × ℂ => north p.1 p.2 := by
  simp only [north_eq]
  fun_prop

theorem south_cont : Continuous fun p : Hemisphere × ℂ => south p.1 p.2 := by
  simp only [south_eq, north_eq]
  fun_prop

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

theorem Body.plane (h : Body K) {i : ℂ →ₗ[ℝ] E} (hi : Injective i) : Body (i ⁻¹' K) := by
  have e := LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨e.isCompact_preimage h.compact, h.convex.linear_preimage _,
    e.continuous.continuousAt.preimage_mem_nhds (by rw [map_zero]; exact h.origin)⟩

theorem planeGauge (i : ℂ →ₗ[ℝ] E) (z : ℂ) : gauge (i ⁻¹' K) z = gauge K (i z) := by
  simp only [gauge_def', mem_preimage, map_smul]

theorem planeFrontier (h : Body K) {i : ℂ →ₗ[ℝ] E} (hi : Injective i) (z : ℂ) :
    z ∈ frontier (i ⁻¹' K) ↔ i z ∈ frontier K := by
  rw [← gauge_eq_one_iff_mem_frontier (h.plane hi).convex (h.plane hi).origin,
    planeGauge, gauge_eq_one_iff_mem_frontier h.convex h.origin]

theorem sectionAtlas [FiniteDimensional ℝ E] (dim : 3 ≤ finrank ℝ E) (h : Body K)
    {D : Set ℂ} (d : Body D) (eq : ∀ i : ℂ →ₗ[ℝ] E, Injective i → ∃ a, Carries a D (i ⁻¹' K)) :
    Nonempty (Atlas D) := by
  have rank : finrank ℝ H ≤ finrank ℝ E := by
    rw [finrank_prod, Complex.finrank_real_complex, finrank_self]
    exact dim
  obtain ⟨j, hj⟩ := finrank_le_iff_exists_linearMap.mp rank
  let N := fun u : Hemisphere => (j.comp (north u)) ⁻¹' K
  let S := fun u : Hemisphere => (j.comp (south u)) ⁻¹' K
  have n (u : Hemisphere) : Injective (j.comp (north u)) := hj.comp (north_injective u)
  have s (u : Hemisphere) : Injective (j.comp (south u)) := hj.comp (south_injective u)
  refine familyAtlas d N S (fun u => h.plane (n u)) (fun u => h.plane (s u))
    ?_ ?_ (fun u => eq _ (n u)) (fun u => eq _ (s u)) ?_
  · simp only [N, planeGauge, LinearMap.comp_apply]
    exact (continuous_gauge h.convex h.origin).comp (j.continuous_of_finiteDimensional.comp north_cont)
  · simp only [S, planeGauge, LinearMap.comp_apply]
    exact (continuous_gauge h.convex h.origin).comp (j.continuous_of_finiteDimensional.comp south_cont)
  · intro t z
    simp only [S, N, planeGauge, LinearMap.comp_apply, equator]
    rw [planes_seam]

end Auerbach
