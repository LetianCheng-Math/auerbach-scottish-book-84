import Auerbach.Parameters

/-! A continuous family in one orbit has local lifts as soon as the smooth
observations with continuous first variations separate that orbit. -/
noncomputable section
open Set Function Filter Topology
namespace Auerbach
variable {X E V : Type} [MetricSpace X] [LocallyConnectedSpace X]
  [NormedRing E] [NormedAlgebra ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

private theorem normalizeFinite (r : X → E) (hr : ∀ y, IsUnit (r y)) (x : X)
    (F : E → V) (hf : Observation r F) (g : E) (hg : IsUnit g)
    (hs : Surjective (fderiv ℝ F g)) :
    ∃ (U : Set X) (a : X → E), IsOpen U ∧ x ∈ U ∧ IsConnected U ∧ ContinuousOn a U ∧
      ∀ y ∈ U, IsUnit (a y) ∧ F (a y * r y) = F g ∧ Surjective (fderiv ℝ F (a y * r y)) := by
  let _ := FiniteDimensional.complete ℝ E
  let u := (hr x).unit
  let b := g * (↑u⁻¹ : E)
  have ub : IsUnit b := hg.mul u⁻¹.isUnit
  have eq : b * r x = g := by change (g * (↑u⁻¹ : E)) * ↑u = g; simp [mul_assoc]
  let D := fun (y : X) (h : E) => fderiv ℝ (fun z => F (z * r y)) h
  have diff (y : X) (h : E) (hh : IsUnit h) : HasFDerivAt (fun z => F (z * r y)) (D y h) h :=
    (((hf.smooth _ (hh.mul (hr y))).differentiableAt one_ne_zero).comp h
      (show DifferentiableAt ℝ (fun z => z * r y) h by fun_prop)).hasFDerivAt
  have ds : Surjective (D x b) := by
    let R := (ContinuousLinearMap.mul ℝ E).flip (r x)
    have hd : DifferentiableAt ℝ F (R b) := by
      change DifferentiableAt ℝ F (b * r x)
      rw [eq]
      exact (hf.smooth _ hg).differentiableAt one_ne_zero
    have h := (hd.hasFDerivAt.comp b R.hasFDerivAt).fderiv
    rw [show R b = g from eq] at h
    change Surjective (fderiv ℝ (F ∘ R) b)
    rw [h]
    intro v
    obtain ⟨w, hw⟩ := hs v
    refine ⟨w * (↑u⁻¹ : E), ?_⟩
    change fderiv ℝ F g ((w * (↑u⁻¹ : E)) * ↑u) = v
    simpa [mul_assoc] using hw
  obtain ⟨B, hb⟩ := rightSection ds
  let a := fun t => b + B t
  have ca : Continuous a := continuous_const.add B.continuous
  have a0 : a 0 = b := by simp [a]
  have da (t : V) : HasFDerivAt a B t := B.hasFDerivAt.const_add b
  let G := fun y t => F (a t * r y) - F g
  have dG (y : X) (t : V) (ht : IsUnit (a t)) :
      HasFDerivAt (G y) ((D y (a t)).comp B) t :=
    ((diff y _ ht).comp t (da t)).sub_const _
  have slope : fderiv ℝ (G x) 0 = ContinuousLinearMap.id ℝ V := by
    rw [(dG x 0 (a0.symm ▸ ub)).fderiv, a0, hb]
  have unit : ∀ᶠ t in 𝓝 (0 : V), IsUnit (a t) :=
    ca.continuousAt.eventually (Units.isOpen.eventually_mem (show IsUnit (a 0) by rwa [a0]))
  have du : ∀ᶠ p : X × V in 𝓝 (x, 0), IsUnit (a p.2) := (show Tendsto Prod.snd (𝓝 (x, (0 : V))) (𝓝 0) from continuous_snd.continuousAt).eventually unit
  have dc : ContinuousAt (fun p : X × V => fderiv ℝ (G p.1) p.2) (x, 0) := by
    have cv : ContinuousAt (fun p : X × V => D p.1 (a p.2)) (x, 0) :=
      (hf.deriv x _ (show IsUnit (a 0) by rwa [a0])).comp (x := (x, (0 : V))) (f := fun p : X × V => (p.1, a p.2))
        (continuous_fst.prodMk (ca.comp continuous_snd)).continuousAt
    apply (cv.clm_comp (continuousAt_const (y := B))).congr_of_eventuallyEq
    filter_upwards [du] with p hp using (dG _ _ hp).fderiv
  let P := fun y t => IsUnit (a t) ∧ Surjective (fderiv ℝ (G y) t)
  have reg : ∀ᶠ p : X × V in 𝓝 (x, 0), P p.1 p.2 ∧ DifferentiableAt ℝ (G p.1) p.2 ∧
      ContinuousAt (fun y => G y p.2) p.1 := by
    have s0 : Surjective (fderiv ℝ (G x) 0) := by rw [slope]; exact surjective_id
    filter_upwards [du, surj_near dc s0] with p h1 h2
    exact ⟨⟨h1,h2⟩, (dG _ _ h1).differentiableAt, ((hf.values p.1 _ h1).comp (f := fun y : X => (y, a p.2))
      (continuous_id.prodMk continuous_const).continuousAt).sub continuousAt_const⟩
  obtain ⟨U, t, op, mem, con, ct, sol⟩ :=
    parameterZero x G P (by unfold G; rw [a0, eq, sub_self]) slope dc reg
  refine ⟨U, a ∘ t, op, mem, con, ca.comp_continuousOn ct, fun y hy => ?_⟩
  obtain ⟨he, hu, hsur⟩ := sol y hy
  refine ⟨hu, sub_eq_zero.mp he, ?_⟩
  let ψ := fun v => a v * r y
  have dp : DifferentiableAt ℝ ψ (t y) :=
    (da _).differentiableAt.mul (differentiableAt_const _)
  have df : DifferentiableAt ℝ F (ψ (t y)) :=
    (hf.smooth _ (hu.mul (hr y))).differentiableAt one_ne_zero
  have e := ((df.hasFDerivAt.comp (t y) dp.hasFDerivAt).sub_const (F g)).fderiv
  change fderiv ℝ (G y) (t y) = _ at e
  rw [e] at hsur
  intro z
  obtain ⟨w, hw⟩ := hsur z
  exact ⟨fderiv ℝ ψ (t y) w, hw⟩

/-- Arbitrary representatives r of a family can be continuously corrected on
the left, locally, so that all scalar observations agree with the base point. -/
theorem localNormalization (r : X → E) (hr : ∀ y, IsUnit (r y)) (x : X) :
    ∃ (U : Set X) (a : X → E), IsOpen U ∧ x ∈ U ∧ ContinuousOn a U ∧
      (∀ y ∈ U, IsUnit (a y)) ∧
      ∀ f : E → ℝ, Observation r f → ∀ y ∈ U, f (a y * r y) = f (a x * r x) := by
  obtain ⟨V, i, j, k, F, g, hf, hg, hs, cnt⟩ := maximalObservation r hr
  obtain ⟨U, a, op, mem, con, ca, reg⟩ := normalizeFinite r hr x F hf g hg hs
  refine ⟨U, a, op, mem, ca, fun y hy => (reg y hy).1, fun f obs y hy => ?_⟩
  have ct : ContinuousOn (fun z => f (a z * r z)) U :=
    fun z hz => (obs.values z _ (reg z hz).1).comp_continuousWithinAt (f := fun w => (w,a w))
      (continuousWithinAt_id.prodMk (ca z hz))
  exact constantOfCountable con.isPreconnected _ ct (cnt f obs (F g))
    (fun z hz => ⟨_, ⟨(reg z hz).1.mul (hr z), (reg z hz).2⟩, rfl⟩) hy mem

end Auerbach
