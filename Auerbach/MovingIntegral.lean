import Auerbach.Normalize
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Integrating a compactly supported test over a moving cone. -/
noncomputable section
open Set Function Topology Filter Metric MeasureTheory
namespace Auerbach

abbrev Mat (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] W

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W]

omit [MeasurableSpace W] [BorelSpace W] in
theorem jacobianSmooth {g : Mat W} (hg : IsUnit g) :
    ContDiffAt ℝ 1 (fun a : Mat W => |a.det|) g := by
  classical
  let _ := FiniteDimensional.complete ℝ W
  let b := Module.finBasis ℝ W
  have smooth : ContDiff ℝ 1 (fun a : Mat W => a.det) := by
    change ContDiff ℝ 1 (fun a : Mat W => LinearMap.det a.toLinearMap)
    simp_rw [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
    have entry (i j : Fin (Module.finrank ℝ W)) :
        ContDiff ℝ 1 (fun a : Mat W => b.repr (a (b j)) i) :=
      (b.coord i).toContinuousLinearMap.contDiff.comp
        (contDiff_id.clm_apply contDiff_const)
    fun_prop
  have ne : g.det ≠ 0 :=
    (LinearMap.isUnit_det g.toLinearMap (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hg)).ne_zero
  rcases ne.lt_or_gt with h | h
  · apply smooth.neg.contDiffAt.congr_of_eventuallyEq
    filter_upwards [smooth.continuous.continuousAt.eventually (gt_mem_nhds h)] with a ha
    exact abs_of_neg ha
  · apply smooth.contDiffAt.congr_of_eventuallyEq
    filter_upwards [smooth.continuous.continuousAt.eventually (lt_mem_nhds h)] with a ha
    exact abs_of_pos ha

/-- One compact set contains all inverse images of the support for matrices
near the given invertible matrix, including the support of the first derivative. -/
theorem uniformBound {Z : Type} [NormedAddCommGroup Z] (μ : Measure W) [IsFiniteMeasureOnCompacts μ]
    (T : Mat W → W → Z) (ct : Continuous (uncurry T)) {K : Set W} (hk : IsCompact K)
    (tz : ∀ (a : Mat W) w, a w ∉ K → T a w = 0) {g : Mat W} (hg : IsUnit g) :
    ∃ b : W → ℝ, Integrable b μ ∧ (∀ w, 0 ≤ b w) ∧ ∀ᶠ a in 𝓝 g, ∀ w, ‖T a w‖ ≤ b w := by
  let _ := FiniteDimensional.proper ℝ (Mat W)
  obtain ⟨r, hr, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (Units.isOpen.mem_nhds (show g ∈ {x : Mat W | IsUnit x} from hg))
  let B := closedBall g r
  have ic : ContinuousOn Ring.inverse B := by
    intro a ha
    obtain ⟨u, rfl⟩ := (show IsUnit a from sub ha)
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  let L := (fun p : Mat W × W => Ring.inverse p.1 p.2) '' (B ×ˢ K)
  have cb : IsCompact B := isCompact_closedBall _ _
  have cl : IsCompact L := (cb.prod hk).image_of_continuousOn
    ((ic.comp continuous_fst.continuousOn fun _ h => h.1).clm_apply continuous_snd.continuousOn)
  obtain ⟨M, hm⟩ := (cb.prod cl).exists_bound_of_continuousOn ct.continuousOn
  refine ⟨L.indicator (fun _ => |M|), (integrableOn_const cl.measure_lt_top.ne).integrable_indicator
    cl.measurableSet, fun w => indicator_nonneg (fun _ _ => abs_nonneg _) _, ?_⟩
  filter_upwards [closedBall_mem_nhds g hr] with a ha
  intro w
  by_cases h : w ∈ L
  · rw [indicator_of_mem h]
    exact (hm (a,w) ⟨ha, h⟩).trans (le_abs_self _)
  rw [indicator_of_notMem h, tz, norm_zero]
  intro inK
  apply h
  refine ⟨(a, a w), ⟨ha, inK⟩, ?_⟩
  change (Ring.inverse a * a) w = w
  rw [Ring.inverse_mul_cancel _ (sub ha)]
  rfl

variable {X : Type} [MetricSpace X]

/-- Almost everywhere stability of membership is sufficient for continuity. -/
structure Moving (μ : Measure W) (C : X → Set W) : Prop where
  measurable : ∀ x, MeasurableSet (C x)
  stable : ∀ x, ∀ᵐ w ∂μ, ∀ᶠ y in 𝓝 x, w ∈ C y ↔ w ∈ C x

theorem Moving.integrals {μ : Measure W} [IsFiniteMeasureOnCompacts μ] {C : X → Set W}
    (h : Moving μ C) {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Mat W → W → Z) (ct : Continuous (uncurry T)) {K : Set W} (hk : IsCompact K)
    (tz : ∀ (a : Mat W) w, a w ∉ K → T a w = 0) (x : X) {g : Mat W} (hg : IsUnit g) :
    ContinuousAt (fun p : X × Mat W => ∫ w in C p.1, T p.2 w ∂μ) (x,g) := by
  obtain ⟨b, hi, pos, near⟩ := uniformBound μ T ct hk tz hg
  simp_rw [← integral_indicator (h.measurable _)]
  apply continuousAt_of_dominated (bound := b) _ _ hi
  · filter_upwards [h.stable x] with w hw
    have e : ∀ᶠ p : X × Mat W in 𝓝 (x,g), w ∈ C p.1 ↔ w ∈ C x :=
      (show Tendsto Prod.fst (𝓝 (x,g)) (𝓝 x) from continuous_fst.continuousAt).eventually hw
    by_cases hx : w ∈ C x
    · have co : Continuous (fun p : X × Mat W => T p.2 w) :=
        ct.comp (continuous_snd.prodMk continuous_const)
      apply co.continuousAt.congr_of_eventuallyEq
      filter_upwards [e] with p hp using indicator_of_mem (hp.mpr hx) _
    · apply (continuousAt_const (y := (0 : Z))).congr_of_eventuallyEq
      filter_upwards [e] with p hp using indicator_of_notMem (mt hp.mp hx) _
  · exact Eventually.of_forall fun p =>
      (show Continuous (T p.2) from ct.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable.indicator (h.measurable _)
  · filter_upwards [(show Tendsto Prod.snd (𝓝 (x,g)) (𝓝 g)
      from continuous_snd.continuousAt).eventually near] with p hp
    refine Eventually.of_forall fun w => ?_
    by_cases hw : w ∈ C p.1
    · rw [indicator_of_mem hw]; exact hp _
    · rw [indicator_of_notMem hw, norm_zero]; exact pos _

end Auerbach
