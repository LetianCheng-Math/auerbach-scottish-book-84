import Auerbach.Patching
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.MeanValue

/-! The analytic and countability arguments in the local selection lemma.
The applications to moment integrals on the projective plane require separate input. -/
noncomputable section
open Set Function TopologicalSpace
namespace Auerbach

/-- Y models a regular level set in a chart of the projective group. The test
differentials annihilate the kernel of the differential of the finite list F. -/
theorem countableRegularImage
    {E V Z ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Y : Set E) (orbit : E → Z) (test : ι → Z → ℝ) (F : E → V) (c : V)
    (level : ∀ y ∈ Y, F y = c)
    (smooth : ∀ y ∈ Y, DifferentiableAt ℝ F y)
    (tests : ∀ i, ∀ y ∈ Y, DifferentiableAt ℝ (test i ∘ orbit) y)
    (separate : ∀ x ∈ Y, ∀ y ∈ Y, (∀ i, test i (orbit x) = test i (orbit y)) → orbit x = orbit y)
    (kernel : ∀ i, ∀ y ∈ Y, ∀ v, fderiv ℝ F y v = 0 → fderiv ℝ (test i ∘ orbit) y v = 0)
    (paths : ∀ y : Y, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, ∃ γ : ℝ → E, Differentiable ℝ γ ∧ (∀ t, γ t ∈ Y) ∧ γ 0 = y ∧ γ 1 = z) :
    (orbit '' Y).Countable := by
  obtain ⟨S, cnt, dense⟩ := exists_countable_dense (↥Y)
  apply (cnt.image (fun y : Y => orbit y)).mono
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨U, op, mem, hU⟩ := paths ⟨y, hy⟩
  obtain ⟨z, hz, hzu⟩ := dense.exists_mem_open op ⟨_, mem⟩
  obtain ⟨γ, diff, inY, a, b⟩ := hU z hzu
  refine ⟨z, hz, (separate y hy _ z.property ?_).symm⟩
  intro i
  have zero (t : ℝ) : HasFDerivAt ((test i ∘ orbit) ∘ γ) (0 : ℝ →L[ℝ] ℝ) t := by
    have m := (smooth _ (inY t)).hasFDerivAt.comp t (diff t).hasFDerivAt
    have eq : F ∘ γ = fun _ => c := funext fun r => level _ (inY r)
    rw [eq] at m
    have d := m.unique (hasFDerivAt_const c t)
    have h := (tests i _ (inY t)).hasFDerivAt.comp t (diff t).hasFDerivAt
    convert h using 1
    apply ContinuousLinearMap.ext
    intro r
    exact (kernel i _ (inY t) _ (DFunLike.congr_fun d r)).symm
  have eq := is_const_of_fderiv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).fderiv) 0 1
  simpa only [comp_apply, a, b] using eq

/-- Parameter-dependent Banach fixed points. Joint continuity of the steps is
more than necessary. Continuity in the parameter at each fixed iterate suffices. -/
theorem continuousFixedPoints {X B : Type*} [MetricSpace X] [MetricSpace B]
    [Nonempty B] [CompleteSpace B] {U : Set X}
    (step : X → B → B) {k : NNReal} (contract : ∀ x ∈ U, ContractingWith k (step x))
    (cts : ∀ t, ContinuousOn (fun x => step x t) U) :
    ∃ f : X → B, ContinuousOn f U ∧ ∀ x ∈ U, step x (f x) = f x := by
  classical
  let f := fun x => if h : x ∈ U then ContractingWith.fixedPoint _ (contract x h)
    else Classical.arbitrary B
  have eq (x : X) (hx : x ∈ U) : f x = ContractingWith.fixedPoint _ (contract x hx) :=
    dite_eq_left hx
  have fix (x : X) (hx : x ∈ U) : step x (f x) = f x := by
    rw [eq x hx]
    exact (contract x hx).fixedPoint_isFixedPt
  refine ⟨f, ?_, fix⟩
  intro x hx
  refine Metric.continuousWithinAt_iff.mpr fun ε he => ?_
  have pos := sub_pos.mpr (NNReal.coe_lt_one.mpr (contract x hx).1)
  obtain ⟨δ, hd, near⟩ := Metric.continuousWithinAt_iff.mp (cts (f x) x hx)
    (ε * (1 - k)) (mul_pos he pos)
  refine ⟨δ, hd, fun y hy h => ?_⟩
  have bound := near hy h
  rw [fix x hx, dist_comm] at bound
  rw [dist_comm, eq y hy]
  exact lt_of_le_of_lt ((contract y hy).dist_fixedPoint_le _) ((div_lt_iff₀ pos).mpr bound)

theorem constantOfCountable {X Z : Type*} [TopologicalSpace X] [MetricSpace Z]
    {U : Set X} (connected : IsPreconnected U) (f : X → Z) (cf : ContinuousOn f U)
    {S : Set Z} (cnt : S.Countable) (hs : MapsTo f U S)
    {a b : X} (ha : a ∈ U) (hb : b ∈ U) : f a = f b := by
  let d := fun z => dist (f a) z
  have cd : ContinuousOn (d ∘ f) U := (continuous_const.dist continuous_id).comp_continuousOn cf
  have sub : (d ∘ f) '' U ⊆ d '' S := by rw [image_comp]; exact image_mono hs.image_subset
  have h := Cardinal.Real.Icc_countable_iff.mp
    ((cnt.image d).mono ((connected.intermediate_value ha hb cd).trans sub))
  change dist (f a) (f b) ≤ dist (f a) (f a) at h
  rw [dist_self] at h
  exact dist_eq_zero.mp (le_antisymm h dist_nonneg)

/-- Once the residual is uniformly contractive and its zeros land in a countable
set of normalized images, the inverse adjustments give actual continuous charts. -/
theorem selection {X B Z : Type*} [MetricSpace X] [MetricSpace B] [Nonempty B] [CompleteSpace B]
    [MetricSpace Z] {U : Set X} {x₀ : X} (hx : x₀ ∈ U) (connected : IsPreconnected U)
    (A : X → Set Chart) (step : X → B → B) {k : NNReal}
    (contract : ∀ x ∈ U, ContractingWith k (step x))
    (cts : ∀ t, ContinuousOn (fun x => step x t) U)
    (normalize : X × B → Z) (cn : ContinuousOn normalize (U ×ˢ univ))
    (S : Set Z) (cnt : S.Countable)
    (regular : ∀ x ∈ U, ∀ t, step x t = t → normalize (x, t) ∈ S)
    (adjust : X × B → Chart) (joint : JointOn (U ×ˢ univ) adjust)
    (valid : ∀ x ∈ U, ∀ t t₀, step x₀ t₀ = t₀ →
      normalize (x, t) = normalize (x₀, t₀) → adjust (x, t) ∈ A x) :
    SectionOn A U := by
  obtain ⟨f, cf, fix⟩ := continuousFixedPoints step contract cts
  let p := fun x => (x, f x)
  have cp : ContinuousOn p U := continuousOn_id.prodMk cf
  have mp : MapsTo p U (U ×ˢ univ) := fun _ h => ⟨h, trivial⟩
  have cm := cn.comp cp mp
  have range : MapsTo (normalize ∘ p) U S := fun x h => regular x h _ (fix x h)
  refine ⟨adjust ∘ p, ?_, fun x h => valid x h _ _ (fix x₀ hx)
    (constantOfCountable connected _ cm cnt range h hx)⟩
  let v := fun w : X × Circle => (p w.1, w.2)
  have cv : ContinuousOn v (U ×ˢ univ) :=
    (cp.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk continuous_snd.continuousOn
  have mv : MapsTo v (U ×ˢ univ) ((U ×ˢ univ) ×ˢ univ) := fun _ h => ⟨mp h.1, h.2⟩
  exact ⟨joint.1.comp cv mv, joint.2.comp cv mv⟩

end Auerbach
