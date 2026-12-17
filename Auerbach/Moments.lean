import Auerbach.MovingIntegral

/-! Smooth separating observations of sets under the general linear group. -/
noncomputable section
open Set Function Topology Filter Metric MeasureTheory
namespace Auerbach

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
  {X : Type} [MetricSpace X] {C : X → Set W}

structure Test (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  val : W → ℝ
  smooth : ContDiff ℝ 1 val
  compact : HasCompactSupport val

namespace Test
variable (φ : Test W)

def eval (a : Mat W) (w : W) := φ.val (a w)

def dEval (a : Mat W) (w : W) : Mat W →L[ℝ] ℝ :=
  (fderiv ℝ φ.val (a w)).comp (ContinuousLinearMap.apply ℝ W w)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem cont : Continuous (uncurry φ.eval) :=
  φ.smooth.continuous.comp (continuous_fst.clm_apply continuous_snd)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem contD : Continuous (uncurry φ.dEval) :=
  ((φ.smooth.continuous_fderiv one_ne_zero).comp
    (continuous_fst.clm_apply continuous_snd)).clm_comp
      ((ContinuousLinearMap.apply ℝ W).continuous.comp continuous_snd)

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem outside (a : Mat W) (w : W) (h : a w ∉ tsupport φ.val) : φ.eval a w = 0 :=
  show φ.val (a w) = 0 from notMem_support.mp (fun s => h (subset_tsupport φ.val s))

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem outsideD (a : Mat W) (w : W) (h : a w ∉ tsupport φ.val) : φ.dEval a w = 0 := by
  unfold dEval
  rw [fderiv_of_notMem_tsupport ℝ h, ContinuousLinearMap.zero_comp]

def raw (μ : Measure W) (S : Set W) (a : Mat W) := ∫ w in S, φ.eval a w ∂μ
def rawD (μ : Measure W) (S : Set W) (a : Mat W) := ∫ w in S, φ.dEval a w ∂μ

theorem raw_deriv (μ : Measure W) [μ.IsAddHaarMeasure] (S : Set W) (a : Mat W) (ha : IsUnit a) :
    HasFDerivAt (φ.raw μ S) (φ.rawD μ S a) a := by
  obtain ⟨b, hb, _, near⟩ := uniformBound μ φ.dEval φ.contD φ.compact φ.outsideD ha
  have me (g : Mat W) : Continuous (φ.eval g) :=
    φ.cont.comp (continuous_const.prodMk continuous_id)
  have de : Continuous (φ.dEval a) := φ.contD.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (φ.eval a) μ := by
    obtain ⟨c, hc, _, bound⟩ := uniformBound μ φ.eval φ.cont φ.compact φ.outside ha
    exact hc.mono' (me a).aestronglyMeasurable (Eventually.of_forall bound.self_of_nhds)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict S)
    (F := φ.eval) (F' := φ.dEval) near
    (Eventually.of_forall fun g => (me g).aestronglyMeasurable)
    hi.integrableOn de.aestronglyMeasurable
    (Eventually.of_forall fun w g h => h w) hb.integrableOn
  exact Eventually.of_forall fun w g _ =>
    ((φ.smooth.differentiable one_ne_zero (g w)).hasFDerivAt.comp g
      (ContinuousLinearMap.apply ℝ W w).hasFDerivAt)

theorem raw_cont (h : Moving μ C) (x : X) {a : Mat W} (ha : IsUnit a) :
    ContinuousAt (fun p : X × Mat W => φ.raw μ (C p.1) p.2) (x,a) :=
  h.integrals φ.eval φ.cont φ.compact φ.outside x ha

theorem rawD_cont (h : Moving μ C) (x : X) {a : Mat W} (ha : IsUnit a) :
    ContinuousAt (fun p : X × Mat W => φ.rawD μ (C p.1) p.2) (x,a) :=
  h.integrals φ.dEval φ.contD φ.compact φ.outsideD x ha

def moment (μ : Measure W) (S : Set W) (a : Mat W) := ∫ w in a '' S, φ.val w ∂μ

theorem change (μ : Measure W) [μ.IsAddHaarMeasure] {S : Set W} (hs : MeasurableSet S)
    (a : Mat W) (ha : IsUnit a) : φ.moment μ S a = |a.det| * φ.raw μ S a := by
  let _ := FiniteDimensional.complete ℝ W
  unfold moment raw
  rw [integral_image_eq_integral_abs_det_fderiv_smul μ hs
    (f' := fun _ => a) (fun _ _ => a.hasFDerivAt.hasFDerivWithinAt)
    (ContinuousLinearMap.isUnit_iff_bijective.mp ha).1.injOn, integral_smul]
  rfl

theorem smoothAt (μ : Measure W) [μ.IsAddHaarMeasure] {S : Set W} (hs : MeasurableSet S)
    {a : Mat W} (ha : IsUnit a) : ContDiffAt ℝ 1 (φ.moment μ S) a := by
  let _ := FiniteDimensional.complete ℝ W
  have h : Moving μ (fun _ : ℝ => S) :=
    ⟨fun _ => hs, fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => Iff.rfl⟩
  have cr : ContDiffAt ℝ 1 (φ.raw μ S) a := by
    refine contDiffAt_one_iff.mpr ⟨φ.rawD μ S, {g | IsUnit g}, Units.isOpen.mem_nhds ha, ?_,
      fun g hg => φ.raw_deriv μ S g hg⟩
    exact fun g hg => ((φ.rawD_cont h 0 hg).comp (f := fun z => (0,z))
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  apply ((jacobianSmooth ha).mul cr).congr_of_eventuallyEq
  filter_upwards [Units.isOpen.eventually_mem ha] with g hg using φ.change μ hs g hg

theorem observe {S : Set W} (hs : MeasurableSet S) (h : Moving μ C)
    (r : X → Mat W) (hr : ∀ x, r x '' S = C x) : Observation r (φ.moment μ S) := by
  let _ := FiniteDimensional.complete ℝ W
  let J := fun a : Mat W => |a.det|
  have e (y : X) : (fun a => φ.moment μ S (a * r y)) = φ.moment μ (C y) := by
    funext a
    unfold moment
    rw [← hr, image_image]
    rfl
  have val (x : X) (g : Mat W) (hg : IsUnit g) :
      ContinuousAt (fun p : X × Mat W => φ.moment μ (C p.1) p.2) (x,g) := by
    have cj : ContinuousAt (fun p : X × Mat W => J p.2) (x,g) :=
      (jacobianSmooth hg).continuousAt.comp (x := (x,g)) (f := Prod.snd) continuous_snd.continuousAt
    apply (cj.mul (φ.raw_cont h x hg)).congr_of_eventuallyEq
    filter_upwards [(show Tendsto Prod.snd (𝓝 (x,g)) (𝓝 g) from
      continuous_snd.continuousAt).eventually (Units.isOpen.eventually_mem hg)] with p hp
    exact φ.change μ (h.measurable p.1) p.2 hp
  refine ⟨fun g hg => φ.smoothAt μ hs hg, fun x g hg => ?_, fun x g hg => ?_⟩
  · simpa only [show (fun p : X × Mat W => φ.moment μ S (p.2 * r p.1)) =
        (fun p => φ.moment μ (C p.1) p.2) from funext fun p => congrFun (e p.1) p.2] using val x g hg
  · have cj : ContinuousAt (fun p : X × Mat W => J p.2) (x,g) :=
      (jacobianSmooth hg).continuousAt.comp (x := (x,g)) (f := Prod.snd) continuous_snd.continuousAt
    have cd : ContinuousAt (fun p : X × Mat W => fderiv ℝ J p.2) (x,g) :=
      ((jacobianSmooth hg).continuousAt_fderiv one_ne_zero).comp (x := (x,g)) (f := Prod.snd) continuous_snd.continuousAt
    apply ((cj.smul (φ.rawD_cont h x hg)).add ((φ.raw_cont h x hg).smul cd)).congr_of_eventuallyEq
    filter_upwards [(show Tendsto Prod.snd (𝓝 (x,g)) (𝓝 g) from
      continuous_snd.continuousAt).eventually (Units.isOpen.eventually_mem hg)] with p hp
    rw [e]
    have eq : φ.moment μ (C p.1) =ᶠ[𝓝 p.2] J * φ.raw μ (C p.1) := by
      filter_upwards [Units.isOpen.eventually_mem hp] with u hu using φ.change μ (h.measurable _) u hu
    rw [eq.fderiv_eq]
    exact (((jacobianSmooth hp).differentiableAt one_ne_zero).hasFDerivAt.mul
      (φ.raw_deriv μ _ _ hp)).fderiv

end Test
end Auerbach
