import Auerbach.Homogeneous

/-! A projective identification acts on the two boundary circles in radial coordinates. -/
noncomputable section
open Set Function Topology
namespace Auerbach

def Realizes (a : Projector) (D T : Set ℂ) (f : Circle → Circle) : Prop :=
  Carries a D T ∧ ∀ u, project a (Body.point D u) = Body.point T (f u)

def allowed (D T : Set ℂ) : Set Chart := {f | ∃ a, Realizes a D T f}

variable {D T L : Set ℂ} {a b : Projector}

theorem Body.point_injective (d : Body D) : Injective (Body.point D) := by
  intro u v e
  have h := congrArg (fun z : ↥(frontier D) => direction z (d.nonzero z.property))
    (show (⟨Body.point D u, d.point_mem u⟩ : ↥(frontier D)) =
      ⟨Body.point D v, d.point_mem v⟩ from Subtype.ext e)
  exact (d.direction_point u).symm.trans (h.trans (d.direction_point v))

theorem Realizes.trans {f g : Circle → Circle} (hf : Realizes a D T f) (hg : Realizes b T L g)
    (d : Body D) (t : Body T) : Realizes (b * a) D L (g ∘ f) := by
  refine ⟨hf.1.mul hg.1, fun u => ?_⟩
  rw [project_mul b a (hf.1.pos d t (d.compact.isClosed.frontier_subset (d.point_mem u))).ne',
    hf.2, hg.2]
  rfl

theorem Realizes.inv {f : Chart} (hf : Realizes a D T f) (d : Body D) (t : Body T) :
    Realizes a⁻¹ T D f.symm := by
  refine ⟨hf.1.inv, fun u => ?_⟩
  have e := hf.2 (f.symm u)
  rw [f.apply_symm_apply] at e
  rw [← e, hf.1.left d t (d.compact.isClosed.frontier_subset (d.point_mem _))]

theorem stableAllowed {X : Type} [TopologicalSpace X] (d : Body D) {P : X → Set ℂ}
    (hp : ∀ x, Body (P x)) : Stable (fun x => allowed D (P x)) := by
  rintro x y f ⟨a, ha⟩ g ⟨b, hb⟩ k ⟨c, hc⟩
  exact ⟨_, (hc.trans (hb.inv d (hp y)) d (hp y)).trans ha d d⟩

theorem actionExists (d : Body D) (t : Body T) (h : Carries a D T) :
    ∃ f : Circle → Circle, Continuous f ∧ Realizes a D T f := by
  let F := fun u => project a (Body.point D u)
  have mem (u : Circle) : F u ∈ frontier T := h.boundary d t (d.point_mem u)
  have cp : Continuous (fun u => (a : Mat H) (liftPt (Body.point D u))) :=
    (a : Mat H).continuous.comp (d.point_continuous.prodMk continuous_const)
  have cf : Continuous F := (cp.snd.inv₀ (fun u =>
    (h.pos d t (d.compact.isClosed.frontier_subset (d.point_mem u))).ne')).smul cp.fst
  exact ⟨_, direction_continuous cf (fun u => t.nonzero (mem u)), h,
    fun u => (t.point_direction (mem u)).symm⟩

theorem chartExists (d : Body D) (t : Body T) (h : Carries a D T) :
    ∃ f : Chart, Realizes a D T f := by
  obtain ⟨f, cf, hf⟩ := actionExists d t h
  obtain ⟨g, cg, hg⟩ := actionExists t d h.inv
  have left (u : Circle) : g (f u) = u := by
    apply d.point_injective
    have e := (hf.trans hg d t).2 u
    rw [inv_mul_cancel, project_one] at e
    exact e.symm
  have right (u : Circle) : f (g u) = u := by
    apply t.point_injective
    have e := (hg.trans hf t d).2 u
    rw [mul_inv_cancel, project_one] at e
    exact e.symm
  exact ⟨⟨⟨f, g, left, right⟩, cf, cg⟩, hf⟩

variable {X : Type} [MetricSpace X]

theorem radialContinuous {P Q : X → Set ℂ} (hp : ∀ x, Body (P x)) (hq : ∀ x, Body (Q x))
    (pc : Continuous fun v : X × Circle => Body.point (P v.1) v.2)
    {U : Set X} {A : X → Projector} (ca : ContinuousOn A U)
    {f : X → Chart} (he : ∀ x ∈ U, Realizes (A x) (P x) (Q x) (f x)) :
    ContinuousOn (fun p : X × Circle => f p.1 p.2) (U ×ˢ univ) := by
  let B := U ×ˢ (univ : Set Circle)
  let Z := fun p : X × Circle => (A p.1 : Mat H) (liftPt (Body.point (P p.1) p.2))
  have cz : ContinuousOn Z B :=
    (Units.continuous_val.comp_continuousOn
      (ca.comp continuous_fst.continuousOn (fun _ h => h.1))).clm_apply
        (pc.prodMk continuous_const).continuousOn
  let M := fun p : X × Circle => project (A p.1) (Body.point (P p.1) p.2)
  have cm : ContinuousOn M B := (cz.snd.inv₀ (fun p h =>
    ((he p.1 h.1).1.pos (hp p.1) (hq p.1)
      ((hp p.1).compact.isClosed.frontier_subset ((hp p.1).point_mem p.2))).ne')).smul cz.fst
  have e (p : X × Circle) (h : p ∈ B) : M p = Body.point (Q p.1) (f p.1 p.2) :=
    (he p.1 h.1).2 p.2
  have ne (p : X × Circle) (h : p ∈ B) : M p ≠ 0 := by
    rw [e p h]
    exact (hq p.1).nonzero ((hq p.1).point_mem _)
  apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
  apply ((cm.norm.inv₀ (fun p h => norm_ne_zero_iff.mpr (ne p h))).smul cm).congr
  intro p h
  change (f p.1 p.2 : ℂ) = ‖M p‖⁻¹ • M p
  rw [e p h]
  exact congrArg (fun u : Circle => (u : ℂ)) ((hq p.1).direction_point _).symm

theorem localAllowed [LocallyConnectedSpace X] (d : Body D) {P : X → Set ℂ}
    (hp : ∀ x, Body (P x)) (cp : Continuous fun v : X × ℂ => gauge (P v.1) v.2)
    (orbit : ∀ x, ∃ a, Carries a D (P x)) : LocalCharts fun x => allowed D (P x) := by
  classical
  intro x
  have h := movingCone hp (fun z => cp.comp (continuous_id.prodMk (continuous_const (y := z))))
  obtain ⟨U, A, op, mem, ca, ha⟩ :=
    localLinearLift d.cone_closed d.cone_convex d.cone_full h orbit x
  have chooseChart (y : X) : ∃ f : Chart, y ∈ U → Realizes (A y) D (P y) f := by
    by_cases hy : y ∈ U
    · obtain ⟨f, hf⟩ := chartExists d (hp y) (ha y hy)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨Homeomorph.refl Circle, fun h => False.elim (hy h)⟩
  choose f hf using chooseChart
  refine ⟨U, op, mem, f, ⟨?_, ?_⟩, fun y hy => ⟨A y, hf y hy⟩⟩
  · exact radialContinuous (fun _ => d) hp (d.point_continuous.comp continuous_snd) ca hf
  · have cc : Continuous fun v : X × Circle => (v.2 : ℂ) :=
      continuous_subtype_val.comp continuous_snd
    have po : Continuous fun v : X × Circle => Body.point (P v.1) v.2 :=
      ((cp.comp (continuous_fst.prodMk cc)).inv₀ fun v =>
        ((hp v.1).pos v.2.coe_ne_zero).ne').smul cc
    exact radialContinuous hp (fun _ => d) po ca.inv
      (f := fun y => (f y).symm) (fun y hy => (hf y hy).inv d (hp y))

end Auerbach
