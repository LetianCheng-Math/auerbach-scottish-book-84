import Auerbach.Gauge

/-! A pointed projective automorphism without a periodic boundary point forces a conic. -/
noncomputable section
open Set Function
namespace Auerbach

private theorem unitMultiplier (s : ℂ → ℝ) (hc : Continuous s)
    (hp : ∀ z, z ≠ 0 → 0 < s z) (hs : ∀ r : ℝ, 0 < r → ∀ z, s (r • z) = r * s z)
    {w : ℂ} (hi : ∀ z, s (w * z) = s z) : ‖w‖ = 1 := by
  have wn : w ≠ 0 := by
    intro h
    have k := hs 2 (by norm_num) 1
    have l := hi 1
    have m := hi ((2 : ℝ) • (1 : ℂ))
    rw [h, zero_mul] at l m
    linarith [hp 1 one_ne_zero]
  have wp := norm_pos_iff.mpr wn
  let f : Circle → ℝ := fun z => s z
  have cf : Continuous f := hc.comp continuous_subtype_val
  have step (z : Circle) : ∃ y : Circle, f z = ‖w‖ * f y := by
    let v := ‖w‖⁻¹ • (w * (z : ℂ))
    have hv : ‖v‖ = 1 := by
      simp [v, wp.ne']
    refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv⟩, ?_⟩
    change s z = ‖w‖ * s v
    rw [← hs _ wp, show ‖w‖ • v = _ from smul_inv_smul₀ wp.ne' _, hi]
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty cf.continuousOn
  obtain ⟨y, e⟩ := step x
  obtain ⟨u, _, hu⟩ := isCompact_univ.exists_isMinOn univ_nonempty cf.continuousOn
  obtain ⟨v, d⟩ := step u
  apply le_antisymm
  · apply le_of_mul_le_mul_right _ (show 0 < f v from hp _ v.coe_ne_zero)
    rw [one_mul, ← d]
    exact hu (mem_univ v)
  · apply le_of_mul_le_mul_right _ (show 0 < f y from hp _ y.coe_ne_zero)
    rw [one_mul, ← e]
    exact hx (mem_univ y)

private theorem radial (f : ℂ → ℝ) (hc : Continuous f)
    (hs : ∀ r : ℝ, 0 ≤ r → ∀ z, f (r • z) = r * f z)
    (a : Circle) (hi : ∀ n : ℕ, 0 < n → a ^ n ≠ 1)
    (ha : ∀ z, f ((a : ℂ) * z) = f z) (z : ℂ) : f z = ‖z‖ * f 1 := by
  have hpow (n : ℕ) : f ((a ^ n : Circle) : ℂ) = f 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Circle.coe_mul, ha, ih]
  have e : (fun u : Circle => f u) = fun _ => f 1 :=
    (densePowers a hi).equalizer (hc.comp continuous_subtype_val) continuous_const (funext hpow)
  by_cases h : z = 0
  · simpa [h] using hs 0 le_rfl 1
  have hp := norm_pos_iff.mpr h
  let v := ‖z‖⁻¹ • z
  have hv : ‖v‖ = 1 := by simp [v, hp.ne']
  have h1 : f v = f 1 := congrFun e ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  rw [← h1, ← hs _ hp.le, show ‖z‖ • v = z from smul_inv_smul₀ hp.ne' _]

namespace PointedAction
variable {D : Set ℂ} {g : ℂ → ℂ} (a : PointedAction D g)
include a

theorem gaugeFormula (ap : AperiodicOn g (frontier D)) :
    ∃ (B : ℂ ≃ₗ[ℝ] ℂ) (L : ℂ →ₗ[ℝ] ℝ) (c : ℝ),
      ∀ x, gauge D x = ‖B x‖ * c + L x := by
  obtain ⟨T, w, act⟩ := normalForm a.A.toLinearMap (a.noLine ap)
  change ∀ z, a.A (T z) = T (w * z) at act
  have ne (z : ℂ) (hz : z ≠ 0) : T z ≠ 0 := (map_ne_zero_iff _ T.injective).mpr hz
  have cont := continuous_gauge a.body.convex a.body.origin
  have ht := T.toLinearMap.continuous_of_finiteDimensional
  change Continuous T at ht
  have hw : ‖w‖ = 1 := by
    apply unitMultiplier (fun z => gauge D (T z) + gauge D (-T z))
    · exact (cont.comp ht).add (cont.comp ht.neg)
    · exact fun z hz => add_pos (a.body.pos (ne z hz)) (a.body.pos (neg_ne_zero.mpr (ne z hz)))
    · intro r hr z
      rw [map_smul, ← smul_neg, gauge_smul_of_nonneg hr.le, gauge_smul_of_nonneg hr.le,
        smul_eq_mul, smul_eq_mul, mul_add]
    · intro z
      rw [← act, ← map_neg, a.cocycle, a.cocycle, map_neg]
      ring
  let u : Circle := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  have hi (n : ℕ) (hn : 0 < n) : u ^ n ≠ 1 := by
    intro e
    have he : w ^ n = 1 := by simpa only [Circle.coe_pow, Circle.coe_one] using congrArg (fun z : Circle => (z : ℂ)) e
    have orbit (j : ℕ) : a.A^[j] (T 1) = T (w ^ j) := by
      induction j with
      | zero => simp
      | succ j ih => rw [iterate_succ_apply', ih, act, pow_succ']
    exact a.noReturn ap (ne 1 one_ne_zero) hn one_pos (by rw [orbit, he, one_smul])
  obtain ⟨L, hL⟩ := a.coboundary ap
  let f := fun z => gauge D (T z) - L (T z)
  have cf : Continuous f := (cont.comp ht).sub (L.continuous_of_finiteDimensional.comp ht)
  have sf (r : ℝ) (hr : 0 ≤ r) (z : ℂ) : f (r • z) = r * f z := by
    unfold f
    rw [map_smul, gauge_smul_of_nonneg hr, map_smul, smul_eq_mul, smul_eq_mul, mul_sub]
  have af (z : ℂ) : f ((u : ℂ) * z) = f z := by
    change gauge D (T (w * z)) - L (T (w * z)) = gauge D (T z) - L (T z)
    rw [← act, a.cocycle]
    linarith [hL (T z)]
  refine ⟨T.symm, L, f 1, fun x => ?_⟩
  rw [← radial f cf sf u hi af]
  unfold f
  rw [T.apply_symm_apply, sub_add_cancel]

end PointedAction
end Auerbach
