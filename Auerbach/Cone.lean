import Auerbach.LocalLift
import Auerbach.Atlas

/-! A convex disc as a closed homogeneous cone, with its apex at zero. -/
noncomputable section
open Set Function Topology Filter Metric MeasureTheory
namespace Auerbach

abbrev H := ℂ × ℝ
def cone (D : Set ℂ) : Set H := {w | gauge D w.1 ≤ w.2}
def liftPt (z : ℂ) : H := (z, 1)

namespace Body
variable {D : Set ℂ} (h : Body D)
include h

theorem mem_iff (z : ℂ) : z ∈ D ↔ gauge D z ≤ 1 := by
  rw [gauge_le_one_iff_mem_closure h.convex h.origin, h.compact.isClosed.closure_eq]

theorem cone_closed : IsClosed (cone D) :=
  isClosed_le ((continuous_gauge h.convex h.origin).comp continuous_fst) continuous_snd

theorem cone_convex : Convex ℝ (cone D) := by
  intro x hx y hy a b ha hb _
  change gauge D (a • x.1 + b • y.1) ≤ a * x.2 + b * y.2
  apply le_trans (gauge_add_le h.convex (absorbent_nhds_zero h.origin) _ _)
  rw [gauge_smul_of_nonneg ha, gauge_smul_of_nonneg hb, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem cone_interior (w : H) : w ∈ interior (cone D) ↔ gauge D w.1 < w.2 := by
  constructor
  · intro hw
    have hh : Continuous fun t : ℝ => (w.1, w.2 - t) :=
      continuous_const.prodMk (continuous_const.sub continuous_id)
    have nh := hh.continuousAt (x := 0)
    have e : ∀ᶠ t : ℝ in 𝓝 0, (w.1,w.2 - t) ∈ cone D :=
      nh.eventually (mem_interior_iff_mem_nhds.mp (by simpa using hw))
    have eh : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht, a⟩ := (eh.and (e.filter_mono nhdsWithin_le_nhds)).exists
    change 0 < t at ht
    change gauge D w.1 ≤ w.2 - t at a
    linarith
  · intro hw
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt ((continuous_gauge h.convex h.origin).comp continuous_fst)
        (continuous_snd : Continuous (@Prod.snd ℂ ℝ))).mem_nhds hw) fun z hx =>
        (show gauge D z.1 < z.2 from hx).le)

theorem cone_full : (interior (cone D)).Nonempty :=
  ⟨(0, 1), (h.cone_interior _).mpr (by simp)⟩

theorem cone_frontier (w : H) : w ∈ frontier (cone D) ↔ gauge D w.1 = w.2 := by
  rw [h.cone_closed.frontier_eq, Set.mem_sdiff, h.cone_interior, eq_iff_le_not_lt]
  rfl

theorem positive_height {w : H} (hw : w ∈ cone D) (nz : w ≠ 0) : 0 < w.2 := by
  change gauge D w.1 ≤ w.2 at hw
  by_cases e : w.1 = 0
  · rw [e, gauge_zero] at hw
    exact lt_of_le_of_ne hw (fun k => nz (Prod.ext e k.symm))
  · exact (h.pos e).trans_le hw

theorem lift_mem {z : ℂ} : liftPt z ∈ cone D ↔ z ∈ D := (h.mem_iff z).symm

theorem lift_frontier {z : ℂ} : liftPt z ∈ frontier (cone D) ↔ z ∈ frontier D := by
  rw [h.cone_frontier]
  exact gauge_eq_one_iff_mem_frontier h.convex h.origin

end Body

section MovingDiscs
variable {X : Type} [MetricSpace X] {D : X → Set ℂ}

theorem movingCone (hd : ∀ x, Body (D x)) (hg : ∀ z : ℂ, Continuous fun x => gauge (D x) z) :
    Moving (Measure.addHaar : Measure H) (fun x => cone (D x)) := by
  refine ⟨fun x => (hd x).cone_closed.measurableSet, fun x => ?_⟩
  have ae : ∀ᵐ w ∂(Measure.addHaar : Measure H), w ∉ frontier (cone (D x)) :=
    ae_iff.mpr (by simp [(hd x).cone_convex.addHaar_frontier (Measure.addHaar : Measure H)])
  filter_upwards [ae] with w hw
  rw [(hd x).cone_frontier] at hw
  change ∀ᶠ y in 𝓝 x, gauge (D y) w.1 ≤ w.2 ↔ gauge (D x) w.1 ≤ w.2
  rcases lt_or_gt_of_ne hw with h | h
  · filter_upwards [(hg w.1).continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact iff_of_true (le_of_lt hy) h.le
  · filter_upwards [(hg w.1).continuousAt.eventually (lt_mem_nhds h)] with y hy
    exact iff_of_false (not_le_of_gt hy) (not_le_of_gt h)

end MovingDiscs
end Auerbach
