import Auerbach.Disc
import Auerbach.Rotation

/-! Lift a based family of circle injections and extract an irrational member. -/
noncomputable section
open Set Function Real
namespace Auerbach

def Winds (u : unitInterval → Circle) : Prop :=
  ∀ f : unitInterval → ℝ, Continuous f → (∀ t, Circle.exp (f t) = u t) → f 0 ≠ f 1

def turn (x : ℝ) := Circle.exp (x * (2 * π))

theorem turn_surjective : Surjective turn := by
  intro u
  obtain ⟨x, hx⟩ := Circle.exp_surjective u
  exact ⟨x / (2 * π), by unfold turn; rwa [div_mul_cancel₀ _ (by positivity)]⟩

theorem turn_fibres (x y : ℝ) (e : turn x = turn y) : ∃ m : ℤ, x = y + m := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp e
  exact ⟨m, mul_right_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity) (by rw [add_mul, hm])⟩

theorem circleAperiodic (G : unitInterval → Circle → Circle)
    (hc : Continuous fun p : unitInterval × Circle => G p.1 p.2)
    (h0 : ∀ u, G 0 u = u) (h1 : G 1 1 = 1)
    (inj : ∀ t, Injective (G t)) (hw : Winds fun t => G t 1) :
    ∃ t, AperiodicOn (G t) univ := by
  let P := 2 * π
  have hp : 0 < P := by unfold P; positivity
  let q : C(ℝ, ℝ) := ⟨fun x => x * P, continuous_id.mul continuous_const⟩
  let W : C(unitInterval × ℝ, Circle) := ⟨fun p => G p.1 (turn p.2),
    hc.comp (continuous_fst.prodMk (Circle.exp.continuous.comp (q.continuous.comp continuous_snd)))⟩
  have init (x : ℝ) : W (0, x) = Circle.exp (q x) := h0 _
  let H := Circle.isCoveringMap_exp.liftHomotopy W q init
  have start (x : ℝ) : H (0, x) = x * P := Circle.isCoveringMap_exp.liftHomotopy_zero W q init x
  have lift (t : unitInterval) (x : ℝ) : Circle.exp (H (t, x)) = G t (turn x) :=
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts W q init) (t, x)
  have cont (x : ℝ) : Continuous fun t => H (t, x) :=
    H.continuous.comp (continuous_id.prodMk continuous_const)
  have degree (t : unitInterval) (x : ℝ) : H (t, x + 1) = H (t, x) + P := by
    refine congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (cont (x+1))
      ((cont x).add (continuous_const (y := P))) ?_ 0 ?_) t
    · funext u
      change Circle.exp (H (u, x + 1)) = Circle.exp (H (u, x) + P)
      rw [lift, Circle.exp_add, lift]
      simp [P, turn, add_mul, Circle.exp_add]
    · change H (0, x + 1) = H (0, x) + P
      rw [start, start, add_mul, one_mul]
  have mono (t : unitInterval) : Monotone fun x => H (t, x) := by
    intro x y hxy
    by_contra! e
    have cv := (cont x).sub (cont y)
    obtain ⟨u, hu⟩ := intermediate_value_univ 0 t cv
      (show (0 : ℝ) ∈ Icc (H (0, x) - H (0, y)) (H (t, x) - H (t, y)) from
        ⟨by rw [start, start]; exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hxy hp.le),
         sub_nonneg.mpr (le_of_lt e)⟩)
    have eq : H (u, x) = H (u, y) := sub_eq_zero.mp hu
    have same := inj u (show G u (turn x) = G u (turn y) by rw [← lift, ← lift, eq])
    have he := Circle.isCoveringMap_exp.eq_of_comp_eq (cont x) (cont y)
      (funext fun v => (lift v x).trans (by rw [same, ← lift]; rfl)) u eq
    exact e.ne (congrFun he t).symm
  let L : unitInterval → CircleDeg1Lift := fun t =>
    ⟨⟨fun x => H (t, x) / P, fun _ _ e => div_le_div_of_nonneg_right (mono t e) hp.le⟩,
      fun x => by
        change H (t, x + 1) / P = H (t, x) / P + 1
        rw [degree, add_div, div_self hp.ne']⟩
  have cl : Continuous fun p : unitInterval × ℝ => L p.1 p.2 := H.continuous.div_const _
  have hbase (t : unitInterval) : Circle.exp (H (t, 0)) = G t 1 := by
    simpa [turn] using lift t 0
  have start0 : H (0, 0) = 0 := by rw [start, zero_mul]
  obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp ((hbase 1).trans h1)
  have nz : k ≠ 0 := by
    intro e
    apply hw _ (cont 0) hbase
    simp [start0, hk, e]
  obtain ⟨t, irrational⟩ := irrationalMember L cl
    (show H (0, 0) / P = 0 by rw [start0, zero_div]) nz
    (show H (1, 0) / P = k by rw [hk]; exact mul_div_cancel_right₀ _ hp.ne')
  refine ⟨t, aperiodicOfLift irrational turn (by rw [turn_surjective.range_eq]) turn_fibres ?_⟩
  intro x
  change Circle.exp (H (t, x) / P * P) = G t (turn x)
  rw [div_mul_cancel₀ _ hp.ne', lift]

end Auerbach
