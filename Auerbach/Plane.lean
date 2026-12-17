import Auerbach.Ellipsoid
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.Module

/-! The real normal form and the density argument for an aperiodic planar action. -/
noncomputable section
open Set
namespace Auerbach

private theorem coordinates (u v : ℂ) (hu : u ≠ 0) (hv : ∀ r : ℝ, v ≠ r • u) :
    ∃ T : ℂ ≃ₗ[ℝ] ℂ, ∀ z : ℂ, T z = z.re • u + z.im • v := by
  let B := (LinearMap.toSpanSingleton ℝ ℂ u).comp Complex.reLm +
    (LinearMap.toSpanSingleton ℝ ℂ v).comp Complex.imLm
  have inj : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro z e
    change z.re • u + z.im • v = 0 at e
    by_cases h : z.im = 0
    · rw [h, zero_smul, add_zero] at e
      exact Complex.ext ((smul_eq_zero.mp e).resolve_right hu) h
    · exfalso
      apply hv (z.im⁻¹ * -z.re)
      rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right e, inv_smul_smul₀ h]
  exact ⟨LinearEquiv.ofInjectiveEndo B inj, fun _ => rfl⟩

/-- No real eigenline implies conjugacy to multiplication by a complex scalar. -/
theorem normalForm (A : ℂ →ₗ[ℝ] ℂ) (noLine : ∀ x : ℂ, x ≠ 0 → ∀ r : ℝ, A x ≠ r • x) :
    ∃ (T : ℂ ≃ₗ[ℝ] ℂ) (w : ℂ), ∀ z, A (T z) = T (w * z) := by
  let x : ℂ := 1
  have hx : x ≠ 0 := one_ne_zero
  obtain ⟨B, hb⟩ := coordinates x (A x) hx (noLine x hx)
  let p := B.symm (A (A x))
  let t := p.im / 2
  have rel : A (A x) = p.re • x + (2 * t) • A x := by
    rw [show 2 * t = p.im by unfold t; ring, ← hb, show B p = _ from B.apply_symm_apply _]
  have disc : p.re + t ^ 2 < 0 := by
    by_contra! hd
    let r := Real.sqrt (p.re + t ^ 2)
    have hr : p.re = r ^ 2 - t ^ 2 := by
      have : r ^ 2 = p.re + t ^ 2 := Real.sq_sqrt hd
      linarith
    have hy : A x - (t - r) • x ≠ 0 := sub_ne_zero.mpr (noLine x hx _)
    apply noLine _ hy (t + r)
    rw [map_sub, map_smul, rel, hr]
    module
  let s := Real.sqrt (-(p.re + t ^ 2))
  have hs : 0 < s := Real.sqrt_pos.mpr (neg_pos.mpr disc)
  have hs' : p.re = -s ^ 2 - t ^ 2 := by
    have : s ^ 2 = -(p.re + t ^ 2) := Real.sq_sqrt (neg_pos.mpr disc).le
    linarith
  let v := s⁻¹ • (A x - t • x)
  have sv : s • v = A x - t • x := smul_inv_smul₀ hs.ne' _
  have hv (r : ℝ) : v ≠ r • x := by
    intro h
    rw [h] at sv
    apply noLine x hx (s * r + t)
    rw [add_smul, mul_smul, sv, sub_add_cancel]
  have av : A v = (-s) • x + t • v := by
    apply smul_right_injective ℂ hs.ne'
    dsimp only
    rw [← map_smul, sv, map_sub, map_smul, rel, hs', smul_add, smul_comm s t v, sv]
    module
  obtain ⟨T, hT⟩ := coordinates x v hx hv
  refine ⟨T, ⟨t, s⟩, fun z => ?_⟩
  have ax : A x = s • v + t • x := by rw [sv, sub_add_cancel]
  rw [hT, hT, map_add, map_smul, map_smul, av, ax, Complex.mul_re, Complex.mul_im]
  change z.re • (s • v + t • x) + z.im • ((-s) • x + t • v) =
    (t * z.re - s * z.im) • x + (t * z.im + s * z.re) • v
  module

theorem densePowers (a : Circle) (hi : ∀ n : ℕ, 0 < n → a ^ n ≠ 1) :
    DenseRange fun n : ℕ => a ^ n := by
  let e := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  obtain ⟨b, rfl⟩ := e.surjective a
  have powers (n : ℕ) : e (n • b) = e b ^ n := by
    simp [e, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_nsmul]
  have inf : addOrderOf b = 0 := by
    by_contra nz
    apply hi (addOrderOf b) (Nat.pos_of_ne_zero nz)
    rw [← powers, addOrderOf_nsmul_eq_zero]
    simp [e, AddCircle.homeomorphCircle_apply]
  have dh : DenseRange fun n : ℕ => n • b :=
    denseRange_zsmul_iff_nsmul.mp (AddCircle.denseRange_zsmul_iff.mpr inf)
  have := e.surjective.denseRange.comp dh e.continuous
  simpa only [Function.comp_def, powers] using this

end Auerbach
