import Auerbach.Ellipsoid
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.Separation

/-! Support functions determine compact convex sets. Compute them for affine balls. -/
noncomputable section
open Set Metric Module
namespace Auerbach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def support (K : Set E) (x : E) := sSup ((inner ℝ x) '' K)

omit [FiniteDimensional ℝ E] in
theorem support_max {K : Set E} (hc : IsCompact K) (hne : K.Nonempty) (x : E) :
    IsGreatest ((inner ℝ x) '' K) (support K x) := by
  obtain ⟨y, hy, h⟩ := hc.exists_isMaxOn hne (f := inner ℝ x)
    (continuous_const.inner continuous_id).continuousOn
  have m : IsGreatest ((inner ℝ x) '' K) (inner ℝ x y) :=
    ⟨⟨y, hy, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact h hz⟩
  unfold support
  rwa [m.csSup_eq]

theorem support_subset {K D : Set E} (hc : IsCompact K) (hn : K.Nonempty)
    (hd : IsCompact D) (dn : D.Nonempty) (cv : Convex ℝ D)
    (e : ∀ x, support K x = support D x) : K ⊆ D := by
  let _ := FiniteDimensional.complete ℝ E
  intro x hx
  by_contra h
  obtain ⟨g, u, small, large⟩ := geometric_hahn_banach_closed_point cv hd.isClosed h
  let y := (InnerProductSpace.toDual ℝ E).symm g
  have repr (z : E) : inner ℝ y z = g z := InnerProductSpace.toDual_symm_apply
  obtain ⟨z, hz, ez⟩ := (support_max hd dn y).1
  have le := (support_max hc hn y).2 (show inner ℝ y x ∈ _ from ⟨x, hx, rfl⟩)
  rw [e, ← ez, repr, repr] at le
  exact (not_lt_of_ge le) ((small z hz).trans large)

omit [FiniteDimensional ℝ E] in
theorem ballMaximum (x : E) :
    IsGreatest ((inner ℝ x) '' closedBall (0 : E) 1) ‖x‖ := by
  constructor
  · by_cases h : x = 0
    · exact ⟨0, by simp, by simp [h]⟩
    have hp := norm_pos_iff.mpr h
    refine ⟨‖x‖⁻¹ • x, mem_closedBall_zero_iff.mpr ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hp.ne', one_mul]
  · rintro _ ⟨z, hz, rfl⟩
    exact (real_inner_le_norm x z).trans
      (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hz))

theorem adjointEquiv (A : E ≃ₗ[ℝ] E) :
    ∃ B : E ≃ₗ[ℝ] E, B.toLinearMap = LinearMap.adjoint A.toLinearMap := by
  have inj : Function.Injective (LinearMap.adjoint A.toLinearMap) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have m := A.toLinearMap.adjoint_inner_left (A.symm x) x
    change inner ℝ _ _ = inner ℝ x (A (A.symm x)) at m
    rw [hx, inner_zero_left, A.apply_symm_apply, real_inner_self_eq_norm_sq] at m
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp m.symm)
  exact ⟨LinearEquiv.ofInjectiveEndo _ inj, rfl⟩

theorem supportAffine (e : E ≃ᵃ[ℝ] E) (x : E) :
    support (e '' closedBall 0 1) x =
    ‖LinearMap.adjoint e.linear.toLinearMap x‖ + inner ℝ (e 0) x := by
  let y := LinearMap.adjoint e.linear.toLinearMap x
  have eq (z : E) : inner ℝ x (e z) = inner ℝ y z + inner ℝ (e 0) x := by
    have m : e z = e.linear z + e 0 := by simpa using e.map_vadd (0 : E) z
    unfold y
    rw [m, inner_add_right, LinearMap.adjoint_inner_left, real_inner_comm (e 0) x]
    rfl
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨v, hv, he⟩ := (ballMaximum y).1
    exact ⟨e v, ⟨v, hv, rfl⟩, by rw [eq, he]⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [eq]
    exact add_le_add_left ((ballMaximum y).2 ⟨z, hz, rfl⟩) _

theorem ellipsoidOfSupport {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) (cv : Convex ℝ K)
    (B : E ≃ₗ[ℝ] E) (L : E →ₗ[ℝ] ℝ) (eq : ∀ x, support K x = ‖B x‖ + L x) : Ellipsoid K := by
  let _ := FiniteDimensional.complete ℝ E
  let c := (InnerProductSpace.toDual ℝ E).symm L.toContinuousLinearMap
  obtain ⟨A, ha⟩ := adjointEquiv B
  let e := A.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E c)
  have formula (x : E) : support K x = support (e '' closedBall 0 1) x := by
    rw [eq, supportAffine, show e.linear.toLinearMap = A.toLinearMap from rfl, ha,
      LinearMap.adjoint_adjoint]
    have e0 : e 0 = c := by change c + A 0 = c; simp
    rw [e0]
    exact congrArg (‖B x‖ + ·) (InnerProductSpace.toDual_symm_apply (x := x)
      (y := L.toContinuousLinearMap)).symm
  let _ := FiniteDimensional.proper ℝ E
  have hd := (isCompact_closedBall (0 : E) 1).image e.continuous_of_finiteDimensional
  have dn : (e '' closedBall 0 1).Nonempty := ⟨e 0, 0, by simp, rfl⟩
  have dc : Convex ℝ (e '' closedBall 0 1) := (convex_closedBall (0 : E) 1).affine_image e.toAffineMap
  have k := Subset.antisymm (support_subset hc hn hd dn dc formula)
    (support_subset hd dn hc hn cv fun x => (formula x).symm)
  refine ⟨e, k, ?_⟩
  let H := (AffineEquiv.toContinuousAffineEquiv e).toHomeomorph
  rw [k]
  change frontier (H '' closedBall 0 1) = H '' sphere 0 1
  rw [← H.image_frontier, frontier_closedBall (0 : E) one_ne_zero]

end Auerbach
