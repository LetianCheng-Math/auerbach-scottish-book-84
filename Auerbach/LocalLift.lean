import Auerbach.Moments
import Mathlib.Topology.Algebra.Group.Units

/-! Local selection in a single linear orbit of full-dimensional closed convex sets.
In particular this applies to unbounded homogenized discs. -/
noncomputable section
open Set Function Topology Filter Metric MeasureTheory
namespace Auerbach
abbrev GLin (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := (Mat W)ˣ

variable {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def linHomeo (a : GLin W) : W ≃ₜ W where
  toFun := (a : Mat W)
  invFun := (↑a⁻¹ : Mat W)
  left_inv w := by change (↑a⁻¹ * (a : Mat W)) w = w; rw [Units.inv_mul]; rfl
  right_inv w := by change ((a : Mat W) * ↑a⁻¹) w = w; rw [Units.mul_inv]; rfl
  continuous_toFun := (a : Mat W).continuous
  continuous_invFun := (↑a⁻¹ : Mat W).continuous

theorem mul_image (a b : Mat W) (S : Set W) :
    (a * b) '' S = a '' (b '' S) := by rw [image_image]; rfl

theorem inv_image (a : GLin W) (S : Set W) : (↑a⁻¹ : Mat W) '' ((a : Mat W) '' S) = S := by
  rw [← mul_image, Units.inv_mul]
  exact image_id _

variable [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] [MetricSpace X]

private theorem compareTests (μ : Measure W) [μ.IsAddHaarMeasure]
    {S T : Set W} (full : closure (interior S) = S) (cl : IsClosed T)
    (eq : ∀ φ : Test W, (∫ w in S, φ.val w ∂μ) = ∫ w in T, φ.val w ∂μ) : S ⊆ T := by
  suffices h : interior S ⊆ T by
    exact full ▸ closure_minimal h cl
  intro w hw
  by_contra out
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (mem_interior_iff_mem_nhds.mp hw) (cl.isOpen_compl.mem_nhds out))
  let b : ContDiffBump w := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  have supp : Function.support b ⊆ S ∩ Tᶜ := by rw [b.support_eq]; exact sub
  have he := eq ⟨b, b.contDiff, b.hasCompactSupport⟩
  change (∫ z in S, b z ∂μ) = ∫ z in T, b z ∂μ at he
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz =>
    notMem_support.mp (fun h => hz (supp h).1)),
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz =>
      notMem_support.mp (fun h => (supp h).2 hz))] at he
  have one : b w ≠ 0 := by rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)]; exact one_ne_zero
  exact (b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (μ := μ) b.hasCompactSupport b.nonneg' one).ne' he

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
private theorem regularImage {S : Set W} (hs : closure (interior S) = S)
    {g : Mat W} (hg : IsUnit g) : closure (interior (g '' S)) = g '' S := by
  obtain ⟨a, rfl⟩ := hg
  change closure (interior (linHomeo a '' S)) = linHomeo a '' S
  rw [← Homeomorph.image_interior, ← Homeomorph.image_closure, hs]

variable [LocallyConnectedSpace X]

/-- A local lift, with no continuity or boundedness assumption on the initial
representatives. The a.e. stability condition is imposed on the sets alone. -/
theorem localLinearLift {μ : Measure W} [μ.IsAddHaarMeasure] {C : X → Set W} {S : Set W}
    (hs : IsClosed S) (cv : Convex ℝ S) (ne : (interior S).Nonempty)
    (hc : Moving μ C) (orbit : ∀ x, ∃ a : GLin W, (a : Mat W) '' S = C x) (x : X) :
    ∃ (U : Set X) (A : X → GLin W), IsOpen U ∧ x ∈ U ∧ ContinuousOn A U ∧
      ∀ y ∈ U, (A y : Mat W) '' S = C y := by
  classical
  let _ := FiniteDimensional.complete ℝ W
  choose v hv using orbit
  let r : X → Mat W := fun y => v y
  have reg : closure (interior S) = S :=
    (cv.closure_interior_eq_closure_of_nonempty_interior ne).trans hs.closure_eq
  obtain ⟨U, a, op, mem, ca, ua, eq⟩ := localNormalization r (fun y => (v y).isUnit) x
  let b : X → GLin W := fun y => if h : y ∈ U then (ua y h).unit else 1
  have eb (y : X) (h : y ∈ U) : (b y : Mat W) = a y := by simp [b, h]
  have cb : ContinuousOn b U :=
    Units.isOpenEmbedding_val.isInducing.continuousOn_iff.mpr (ca.congr fun y h => eb y h)
  refine ⟨U, fun y => (b y)⁻¹ * (b x * v x), op, mem, cb.inv.mul continuousOn_const, ?_⟩
  intro y hy
  have ry := regularImage reg ((ua y hy).mul (v y).isUnit)
  have rx := regularImage reg ((ua x mem).mul (v x).isUnit)
  have e (φ : Test W) := eq _ (φ.observe hs.measurableSet hc r hv) y hy
  have same : (a y * r y) '' S = (a x * r x) '' S :=
    Subset.antisymm (compareTests μ ry (rx ▸ isClosed_closure) e)
      (compareTests μ rx (ry ▸ isClosed_closure) (fun φ => (e φ).symm))
  rw [Units.val_mul, Units.val_mul, eb x mem, mul_image, ← same,
    mul_image, ← eb y hy, inv_image]
  exact hv y

end Auerbach
