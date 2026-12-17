import Auerbach.Regular
import Mathlib.Analysis.Normed.Ring.Units

/-! Maximal finite observations of an orbit. No continuity of the given
representatives is required. -/
noncomputable section
open Set Function Filter Topology Module
namespace Auerbach

variable {X E V : Type} [TopologicalSpace X] [NormedRing E] [NormedAlgebra ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Observations on the group whose values and first derivatives under left
translations are continuous in the family parameter. -/
structure Observation (r : X → E) (F : E → V) : Prop where
  smooth : ∀ g, IsUnit g → ContDiffAt ℝ 1 F g
  values : ∀ x g, IsUnit g → ContinuousAt (fun p : X × E => F (p.2 * r p.1)) (x, g)
  deriv : ∀ x g, IsUnit g → ContinuousAt
    (fun p : X × E => fderiv ℝ (fun a => F (a * r p.1)) p.2) (x, g)

variable {r : X → E} {F : E → V}

theorem Observation.pair [CompleteSpace E] (hr : ∀ x, IsUnit (r x)) (h : Observation r F) {f : E → ℝ} (k : Observation r f) :
    Observation r (fun g => (F g, f g)) := by
  refine ⟨fun g u => (h.smooth g u).prodMk (k.smooth g u),
    fun x g u => (h.values x g u).prodMk (k.values x g u), ?_⟩
  intro x g u
  let D := fun p : X × E => fderiv ℝ (fun a => F (a * r p.1)) p.2
  let d := fun p : X × E => fderiv ℝ (fun a => f (a * r p.1)) p.2
  have ct : ContinuousAt (fun p => (D p).prod (d p)) (x, g) := by
    have hd : ContinuousAt D (x, g) := h.deriv x g u
    have he : ContinuousAt d (x, g) := k.deriv x g u
    have a := (continuousAt_const (y := ContinuousLinearMap.inl ℝ V ℝ)).clm_comp hd
    have b := (continuousAt_const (y := ContinuousLinearMap.inr ℝ V ℝ)).clm_comp he
    have e (p : X × E) : (D p).prod (d p) = (ContinuousLinearMap.inl ℝ V ℝ).comp (D p)
        + (ContinuousLinearMap.inr ℝ V ℝ).comp (d p) := by
      apply ContinuousLinearMap.ext
      intro v
      simp
    simp_rw [e]
    exact a.add b
  apply ct.congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually
    (Units.isOpen.eventually_mem (show (x,g).2 ∈ {y : E | IsUnit y} from u))] with p hp
  have a := (show IsUnit p.2 from hp).mul (hr p.1)
  have b : DifferentiableAt ℝ (fun z : E => z * r p.1) p.2 := by fun_prop
  exact (((h.smooth _ a).differentiableAt one_ne_zero |>.comp p.2 b).hasFDerivAt.prodMk
    (((k.smooth _ a).differentiableAt one_ne_zero |>.comp p.2 b).hasFDerivAt)).fderiv

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- If a scalar differential fails to vanish on the kernel, adding it to the
chosen observations gives another independent coordinate. -/
private theorem extendSurj (A : E →L[ℝ] V) (B : E →L[ℝ] ℝ)
    (hs : Surjective A) (v : E) (ha : A v = 0) (hb : B v ≠ 0) :
    Surjective (A.prod B) := by
  rintro ⟨y, t⟩
  obtain ⟨w, hw⟩ := hs y
  refine ⟨w + ((t - B w) / B v) • v, ?_⟩
  apply Prod.ext
  · change A _ = y
    rw [map_add, map_smul, ha, smul_zero, hw, add_zero]
  · change B _ = t
    rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hb, add_sub_cancel]

def Attained (r : X → E) (n : ℕ) : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (F : E → V) (g : E),
    finrank ℝ V = n ∧ Observation r F ∧ IsUnit g ∧ Surjective (fderiv ℝ F g)

theorem maximalObservation (r : X → E) (hr : ∀ x, IsUnit (r x)) :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V)
      (_ : FiniteDimensional ℝ V) (F : E → V) (g : E),
      Observation r F ∧ IsUnit g ∧ Surjective (fderiv ℝ F g) ∧
      ∀ f : E → ℝ, Observation r f → ∀ c : V,
        (f '' {y | IsUnit y ∧ F y = c ∧ Surjective (fderiv ℝ F y)}).Countable := by
  classical
  let _ := FiniteDimensional.complete ℝ E
  have zero : Attained r 0 := by
    refine ⟨Fin 0 → ℝ, inferInstance, inferInstance, inferInstance, fun _ => 0, 1,
      by simp, ⟨fun _ _ => contDiffAt_const, fun _ _ _ => continuousAt_const, ?_⟩,
      isUnit_one, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    intro x g u
    exact (continuousAt_const (y := (0 : E →L[ℝ] (Fin 0 → ℝ)))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => Subsingleton.elim _ _)
  let n := Nat.findGreatest (Attained r) (finrank ℝ E)
  have hn : Attained r n := Nat.findGreatest_spec (Nat.zero_le _) zero
  obtain ⟨V, i, j, k, F, g, dim, h, unit, surj⟩ := hn
  refine ⟨V, i, j, k, F, g, h, unit, surj, fun f hf c => ?_⟩
  apply countableLevel Units.isOpen h.smooth
    (fun y hy => (hf.smooth y hy).differentiableAt one_ne_zero)
  intro y hy sy v hv
  by_contra bad
  let G := fun z => (F z, f z)
  have sg : Surjective (fderiv ℝ G y) := by
    have eq := ((h.smooth _ hy).differentiableAt one_ne_zero).hasFDerivAt.prodMk
      ((hf.smooth _ hy).differentiableAt one_ne_zero).hasFDerivAt
    unfold G
    rw [eq.fderiv]
    exact extendSurj _ _ sy v hv bad
  have hg : Attained r (finrank ℝ (V × ℝ)) :=
    ⟨V × ℝ, inferInstance, inferInstance, inferInstance, G, y, rfl, h.pair hr hf, hy, sg⟩
  have le : finrank ℝ (V × ℝ) ≤ n := Nat.le_findGreatest
    (LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℝ G y).toLinearMap) sg) hg
  rw [finrank_prod, finrank_self, dim] at le
  omega

end Auerbach
