import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Rotation numbers for a continuous path of degree-one lifts. -/
open Set
namespace Auerbach

theorem continuousTranslation {T : Type*} [MetricSpace T] (H : T → CircleDeg1Lift)
    (hc : Continuous fun tx : T × ℝ => H tx.1 tx.2) :
    Continuous fun t => (H t).translationNumber := by
  have it (n : ℕ) : Continuous fun t => (H t ^ n) 0 := by
    simp only [CircleDeg1Lift.coe_pow]
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      exact hc.comp (continuous_id.prodMk ih)
  refine Metric.continuous_iff.mpr fun b ε he => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (3 / ε)
  have hn' := (div_lt_iff₀ he).mp hn
  have np : 0 < (n : ℝ) := lt_trans (by positivity) hn
  obtain ⟨δ, hd, near⟩ := Metric.continuous_iff.mp (it n) b 1 one_pos
  refine ⟨δ, hd, fun a ha => ?_⟩
  have u := (H a).dist_pow_map_zero_mul_translationNumber_le n
  have v := (H b).dist_pow_map_zero_mul_translationNumber_le n
  have w := near a ha
  rw [Real.dist_eq, abs_le] at u v
  rw [Real.dist_eq, abs_lt] at w ⊢
  constructor <;> apply lt_of_mul_lt_mul_left _ np.le <;> linarith

/-- The lifts need agree with the endpoint translations only at the base point. -/
theorem irrationalMember (H : unitInterval → CircleDeg1Lift)
    (hc : Continuous fun tx : unitInterval × ℝ => H tx.1 tx.2)
    (h0 : H 0 0 = 0) {k : ℤ} (hk : k ≠ 0) (h1 : H 1 0 = k) :
    ∃ t, Irrational (H t).translationNumber := by
  let f := fun t => (H t).translationNumber
  have hf : Continuous f := continuousTranslation H hc
  have f0 : f 0 = (0 : ℤ) := (H 0).translationNumber_of_eq_add_int (x := 0) (by simp [h0])
  have f1 : f 1 = k := (H 1).translationNumber_of_eq_add_int (x := 0) (by simp [h1])
  have ne : f 0 ≠ f 1 := by rw [f0, f1]; exact_mod_cast hk.symm
  have find (a b : unitInterval) (h : f a < f b) : ∃ t, Irrational (f t) := by
    obtain ⟨r, hr, ha, hb⟩ := exists_irrational_btwn h
    obtain ⟨t, ht⟩ := intermediate_value_univ a b hf (show r ∈ Icc (f a) (f b) from ⟨ha.le, hb.le⟩)
    exact ⟨t, ht.symm ▸ hr⟩
  exact ne.lt_or_gt.elim (find 0 1) (find 1 0)

def AperiodicOn {X : Type*} (g : X → X) (S : Set X) : Prop :=
  ∀ x ∈ S, ∀ n : ℕ, 0 < n → g^[n] x ≠ x

/-- Project a lift through any parametrization whose fibres are integer translates. -/
theorem aperiodicOfLift {X : Type*} {g : X → X} {S : Set X} {H : CircleDeg1Lift}
    (hi : Irrational H.translationNumber) (p : ℝ → X) (covers : S ⊆ range p)
    (fibres : ∀ a b, p a = p b → ∃ m : ℤ, a = b + m)
    (action : Function.Semiconj p H g) : AperiodicOn g S := by
  intro x hx n hn per
  obtain ⟨y, rfl⟩ := covers hx
  obtain ⟨m, hm⟩ := fibres _ _ (((action.iterate_right n) y).trans per)
  rw [← H.coe_pow] at hm
  exact hi.ne_rational m n (by simpa using H.translationNumber_of_map_pow_eq_add_int hm hn)

end Auerbach
