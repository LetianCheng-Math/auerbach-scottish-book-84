import Auerbach.Rank
import Mathlib.Topology.Connected.LocallyConnected

/-! Solve the normalization equations with a continuous parameter and C¹ unknown. -/
noncomputable section
open Set Function TopologicalSpace Filter Topology Metric
namespace Auerbach

variable {X V : Type} [MetricSpace X] [LocallyConnectedSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A local zero with a continuous parameter. The extra predicate P allows the
solution to be kept inside any prescribed neighbourhood of the base point. -/
theorem parameterZero (x : X) (G : X → V → V) (P : X → V → Prop) (base : G x 0 = 0)
    (slope : fderiv ℝ (G x) 0 = ContinuousLinearMap.id ℝ V)
    (dc : ContinuousAt (fun p : X × V => fderiv ℝ (G p.1) p.2) (x, 0))
    (reg : ∀ᶠ p : X × V in 𝓝 (x, 0),
      P p.1 p.2 ∧ DifferentiableAt ℝ (G p.1) p.2 ∧ ContinuousAt (fun y => G y p.2) p.1) :
    ∃ (U : Set X) (t : X → V), IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ ContinuousOn t U ∧
      ∀ y ∈ U, G y (t y) = 0 ∧ P y (t y) := by
  classical
  let _ := FiniteDimensional.complete ℝ V
  let H := fun y z => z - G y z
  let k : NNReal := 1 / 2
  have half : (k : ℝ) = 1 / 2 := by simp [k]
  have hk : k < 1 := NNReal.coe_lt_one.mp (by rw [half]; norm_num)
  have c : ContinuousAt (fun p : X × V =>
      ‖ContinuousLinearMap.id ℝ V - fderiv ℝ (G p.1) p.2‖₊) (x, 0) :=
    (continuousAt_const.sub dc).nnnorm
  have small := c.eventually (gt_mem_nhds
    (show ‖ContinuousLinearMap.id ℝ V - fderiv ℝ (G x) 0‖₊ < k by
      rw [slope, sub_self, nnnorm_zero]; unfold k; norm_num))
  obtain ⟨W, hw, B, hb, sub⟩ := mem_nhds_prod_iff.mp (reg.and small)
  obtain ⟨r, hr, rb⟩ := nhds_basis_closedBall.mem_iff.mp hb
  let S := closedBall (0 : V) r
  have z : (0 : V) ∈ S := mem_closedBall_self hr.le
  have cc : ContinuousAt (fun y => H y 0) x :=
    continuousAt_const.sub (reg.self_of_nhds.2.2)
  have close := cc.eventually (ball_mem_nhds (H x 0) (half_pos hr))
  obtain ⟨U, ⟨op, xu, con⟩, us⟩ := (LocallyConnectedSpace.open_connected_basis x).mem_iff.mp
    (inter_mem hw close)
  have good (y : X) (hy : y ∈ U) (v : V) (hv : v ∈ S) :=
    sub (show (y,v) ∈ W ×ˢ B from ⟨(us hy).1, rb hv⟩)
  have lip (y : X) (hy : y ∈ U) : LipschitzOnWith k (H y) S := by
    apply (convex_closedBall (0 : V) r).lipschitzOnWith_of_nnnorm_hasFDerivWithin_le
      (𝕜 := ℝ) (f' := fun v => ContinuousLinearMap.id ℝ V - fderiv ℝ (G y) v)
    · intro v hv
      exact ((hasFDerivAt_id _).sub (good y hy v hv).1.2.1.hasFDerivAt).hasFDerivWithinAt
    · exact fun v hv => le_of_lt (good y hy v hv).2
  have into (y : X) (hy : y ∈ U) : MapsTo (H y) S S := by
    intro v hv
    have d : dist (H y 0) (H x 0) < r / 2 := (us hy).2
    rw [show H x 0 = 0 by simp [H, base]] at d
    have a := (lip y hy).dist_le_mul v hv 0 z
    rw [half] at a
    exact mem_closedBall.mpr ((dist_triangle _ (H y 0) _).trans
      (by linarith [mem_closedBall.mp hv]))
  let _ : Nonempty S := ⟨⟨0, z⟩⟩
  let _ : IsClosed S := isClosed_closedBall
  let step := fun y (v : S) => if h : y ∈ U then (⟨H y v, into y h v.property⟩ : S) else v
  have eq (y : X) (hy : y ∈ U) (v : S) : (step y v : V) = H y v := by simp [step, hy]
  have contract (y : X) (hy : y ∈ U) : ContractingWith k (step y) := by
    refine ⟨hk, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    change dist (step y v : V) (step y w : V) ≤ _
    rw [eq _ hy, eq _ hy]
    exact (lip y hy).dist_le_mul _ v.2 _ w.2
  have cont (v : S) : ContinuousOn (fun y => step y v) U := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have cH : ContinuousOn (fun y => H y v) U :=
      continuousOn_const.sub (fun y hy => (good y hy v v.2).1.2.2.continuousWithinAt)
    exact cH.congr fun y hy => eq y hy v
  obtain ⟨t, ct, ft⟩ := continuousFixedPoints step contract cont
  refine ⟨U, fun y => t y, op, xu, con, continuous_subtype_val.comp_continuousOn ct,
    fun y hy => ⟨?_, (good y hy _ (t y).2).1.1⟩⟩
  have e := eq y hy (t y)
  rw [ft y hy] at e
  exact sub_eq_self.mp e.symm

end Auerbach
