import Auerbach.Plane
import Auerbach.Rotation

/-! The pointed projective formula, its dynamics on rays and the gauge cocycle. -/
noncomputable section
open Set Function
namespace Auerbach

/-- Coordinates are centered at an interior fixed point. -/
structure PointedAction (D : Set ℂ) (g : ℂ → ℂ) where
  body : Body D
  A : ℂ ≃ₗ[ℝ] ℂ
  l : ℂ →ₗ[ℝ] ℝ
  positive : ∀ x ∈ frontier D, 0 < 1 + l x
  formula : ∀ x ∈ frontier D, g x = (1 + l x)⁻¹ • A x
  boundary : MapsTo g (frontier D) (frontier D)

namespace PointedAction
variable {D : Set ℂ} {g : ℂ → ℂ} (a : PointedAction D g)

theorem cocycle (x : ℂ) : gauge D (a.A x) = gauge D x + a.l x := by
  by_cases h : x = 0
  · simp [h]
  let u := (gauge D x)⁻¹ • x
  have hu : u ∈ frontier D := a.body.ray h
  have hp := a.positive u hu
  have m := a.boundary hu
  rw [← gauge_eq_one_iff_mem_frontier a.body.convex a.body.origin, a.formula u hu,
    gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul, inv_mul_eq_div,
    div_eq_iff hp.ne', one_mul] at m
  have p := a.body.pos h
  unfold u at m
  rw [map_smul, gauge_smul_of_nonneg (inv_pos.mpr p).le, map_smul, smul_eq_mul,
    smul_eq_mul] at m
  field_simp at m
  linarith

theorem noReturn (ap : AperiodicOn g (frontier D)) {x : ℂ} (hx : x ≠ 0)
    {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r) : a.A^[n] x ≠ r • x := by
  intro h
  let u := (gauge D x)⁻¹ • x
  have hu : u ∈ frontier D := a.body.ray hx
  have orbit (j : ℕ) :
      g^[j] u ∈ frontier D ∧ ∃ c : ℝ, 0 < c ∧ g^[j] u = c • a.A^[j] x := by
    induction j with
    | zero => exact ⟨hu, _, inv_pos.mpr (a.body.pos hx), rfl⟩
    | succ j ih =>
      obtain ⟨hj, c, hc, e⟩ := ih
      rw [iterate_succ_apply', iterate_succ_apply']
      refine ⟨a.boundary hj, _, mul_pos (inv_pos.mpr (a.positive _ hj)) hc, ?_⟩
      rw [a.formula _ hj, e, map_smul, map_smul, mul_smul]
  obtain ⟨hb, c, hc, e⟩ := orbit n
  rw [h, smul_smul] at e
  rw [← gauge_eq_one_iff_mem_frontier a.body.convex a.body.origin, e,
    gauge_smul_of_nonneg (mul_pos hc hr).le, smul_eq_mul] at hb
  have eq : c * r = (gauge D x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  exact ap u hu n hn (by rw [e, eq])

theorem noLine (ap : AperiodicOn g (frontier D)) (x : ℂ) (hx : x ≠ 0) (r : ℝ) :
    a.A x ≠ r • x := by
  intro h
  have nz : r ≠ 0 := by
    intro z
    rw [z, zero_smul] at h
    exact hx (a.A.injective (by simpa using h))
  apply a.noReturn ap hx (n := 2) (by decide) (sq_pos_of_ne_zero nz)
  change a.A (a.A x) = r ^ 2 • x
  rw [h, map_smul, h, smul_smul, sq]

theorem coboundary (ap : AperiodicOn g (frontier D)) :
    ∃ L : ℂ →ₗ[ℝ] ℝ, ∀ x, L (a.A x) - L x = a.l x := by
  let B := a.A.toLinearMap - LinearMap.id
  have inj : Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x h
    change a.A x - x = 0 at h
    by_contra ne
    exact a.noLine ap x ne 1 (by rw [one_smul, sub_eq_zero.mp h])
  let F := LinearEquiv.ofInjectiveEndo B inj
  refine ⟨a.l.comp F.symm.toLinearMap, fun x => ?_⟩
  rw [← map_sub]
  change a.l (F.symm (F x)) = _
  rw [F.symm_apply_apply]

end PointedAction
end Auerbach
