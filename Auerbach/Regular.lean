import Auerbach.Selection
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FunProp

/-! A regular fibre is locally the image of a differentiable retraction. -/
noncomputable section
open Set Function TopologicalSpace Filter Topology Metric
namespace Auerbach

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ E] in
theorem rightSection {D : E →L[ℝ] V} (hd : Surjective D) :
    ∃ B : V →L[ℝ] E, D.comp B = ContinuousLinearMap.id ℝ V :=
  D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hd)

omit [FiniteDimensional ℝ E] in
theorem surj_near {X : Type*} [TopologicalSpace X] {D : X → E →L[ℝ] V}
    {x : X} (hc : ContinuousAt D x) (hd : Surjective (D x)) :
    ∀ᶠ y in 𝓝 x, Surjective (D y) := by
  let _ := FiniteDimensional.complete ℝ V
  obtain ⟨B, hb⟩ := rightSection hd
  have h : ((D x).comp B).IsInvertible := by
    rw [hb]
    exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  have ct : ContinuousAt (fun y => (D y).comp B) x := hc.clm_comp continuousAt_const
  filter_upwards [ct.eventually h.eventually_nhds] with y hy
  intro v
  obtain ⟨w, hw⟩ := hy.surjective v
  exact ⟨B w, hw⟩

theorem retractLevel {F : E → V} {x : E} (hf : ContDiffAt ℝ 1 F x)
    (hs : Surjective (fderiv ℝ F x)) :
    ∃ R : E → E, R x = x ∧ ContDiffAt ℝ 1 R x ∧
      (∀ᶠ y in 𝓝 x, F (R y) = F x ∧ (F y = F x → R y = y)) := by
  let _ := FiniteDimensional.complete ℝ E
  let _ := FiniteDimensional.complete ℝ V
  obtain ⟨B, hb⟩ := rightSection hs
  let L : E × V →L[ℝ] E := ContinuousLinearMap.fst ℝ E V + B.comp (.snd ℝ E V)
  have l (y : E) : L (y, 0) = y := by change y + B 0 = y; simp
  let p := (x, (0 : V))
  have lp : L p = x := l x
  have cl : ContDiffAt ℝ 1 (F ∘ L) p := (show ContDiffAt ℝ 1 F (L p) by rwa [lp]).comp p
    L.contDiff.contDiffAt
  have iv : ((fderiv ℝ (F ∘ L) p).comp (.inr ℝ E V)).IsInvertible := by
    have d : DifferentiableAt ℝ F (L p) := by rw [lp]; exact hf.differentiableAt one_ne_zero
    rw [(d.hasFDerivAt.comp p L.hasFDerivAt).fderiv, lp, ContinuousLinearMap.comp_assoc]
    have lin : L.comp (.inr ℝ E V) = B := by
      apply ContinuousLinearMap.ext
      intro z
      change 0 + B z = B z
      simp
    rw [lin, hb]
    exact ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
  let f := cl.implicitFunction one_ne_zero iv
  have fx : f x = 0 := cl.implicitFunction_apply_self one_ne_zero iv
  have cf : ContDiffAt ℝ 1 f x := cl.contDiffAt_implicitFunction one_ne_zero iv
  refine ⟨fun y => L (y, f y), by change L (x, f x) = x; rw [fx, l],
    L.contDiff.contDiffAt.comp x (contDiffAt_id.prodMk cf), ?_⟩
  have ct : Tendsto (fun y => (y, (0 : V))) (𝓝 x) (𝓝 p) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [cl.eventually_apply_implicitFunction one_ne_zero iv,
    ct.eventually (cl.eventually_apply_eq_iff_implicitFunction one_ne_zero iv)] with y eq iff
  change F (L (y, f y)) = F (L p) at eq
  change F (L (y, 0)) = F (L p) ↔ f y = 0 at iff
  rw [l, lp] at iff
  exact ⟨eq.trans (congrArg F lp), fun e => by rw [iff.mp e, l]⟩

/-- A one-dimensional observable is locally constant on a regular level if its
differential kills the tangent space at every regular point. -/
theorem countableLevel {U : Set E} (op : IsOpen U) {F : E → V} {f : E → ℝ}
    (cf : ∀ y ∈ U, ContDiffAt ℝ 1 F y) (df : ∀ y ∈ U, DifferentiableAt ℝ f y)
    (kill : ∀ y ∈ U, Surjective (fderiv ℝ F y) →
      ∀ v, fderiv ℝ F y v = 0 → fderiv ℝ f y v = 0) (c : V) :
    (f '' {y ∈ U | F y = c ∧ Surjective (fderiv ℝ F y)}).Countable := by
  let Y := {y ∈ U | F y = c ∧ Surjective (fderiv ℝ F y)}
  obtain ⟨S, cnt, dense⟩ := exists_countable_dense (↥Y)
  apply (cnt.image (fun y : Y => f y)).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨R, rx, cr, er⟩ := retractLevel (cf x hx.1) hx.2.2
  have near : ∀ᶠ z in 𝓝 x, R z ∈ U ∧ Surjective (fderiv ℝ F (R z)) := by
    have ct : Tendsto R (𝓝 x) (𝓝 x) := by simpa only [rx] using cr.continuousAt.tendsto
    exact ct.eventually ((op.eventually_mem hx.1).and
      (surj_near ((cf x hx.1).continuousAt_fderiv one_ne_zero) hx.2.2))
  obtain ⟨r, hr, h⟩ := eventually_nhds_iff_ball.mp
    (near.and ((cr.eventually (by simp)).and er))
  have cd (y : E) (hy : y ∈ ball x r) :
      HasFDerivAt (f ∘ R) (0 : E →L[ℝ] ℝ) y := by
    obtain ⟨⟨u, s⟩, a, _⟩ := h y hy
    have d := (a.differentiableAt one_ne_zero).hasFDerivAt
    have fixed : F ∘ R =ᶠ[𝓝 y] fun _ => F x := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (h z hz).2.2.1
    have eq := (((cf _ u).differentiableAt one_ne_zero).hasFDerivAt.comp y d).fderiv.symm.trans
      (fixed.fderiv_eq.trans (hasFDerivAt_const (F x) y).fderiv)
    convert (df _ u).hasFDerivAt.comp y d using 1
    apply ContinuousLinearMap.ext
    intro v
    exact (kill _ u s _ (DFunLike.congr_fun eq v)).symm
  have hne : ((Subtype.val : Y → E) ⁻¹' ball x r).Nonempty :=
    ⟨⟨x, hx⟩, mem_ball_self hr⟩
  obtain ⟨z, hz, hz'⟩ := dense.exists_mem_open (isOpen_ball.preimage continuous_subtype_val) hne
  have cz := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball x r).isPreconnected
    (fun y hy => (cd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (cd y hy).fderiv) (show (z : E) ∈ ball x r from hz') (mem_ball_self hr)
  exact ⟨z, hz, by simpa only [comp_apply, (h z hz').2.2.2 (z.2.2.1.trans hx.2.1.symm), rx] using cz⟩

end Auerbach
