import Auerbach.Plane
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-! Radial coordinates and the planar fixed point theorem by lifting the displacement angle. -/
noncomputable section
open Set Function Topology
namespace Auerbach

def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩

theorem reconstruct (z : ℂ) (hz : z ≠ 0) :
    ‖z‖ • (direction z hz : ℂ) = z := smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z

theorem direction_continuous {X : Type*} [TopologicalSpace X] {f : X → ℂ}
    (hc : Continuous f) (hn : ∀ x, f x ≠ 0) : Continuous fun x => direction (f x) (hn x) :=
  ((hc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hc).subtype_mk _

theorem angleLift {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : X → Circle) (hc : Continuous f) (x : X) :
    ∃ F : C(X, ℝ), ∀ y, Circle.exp (F y) = f y := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective (f x)
  obtain ⟨F, ⟨_, hF⟩, _⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts ⟨f, hc⟩ x a ha
  exact ⟨F, fun y => congrFun hF y⟩

namespace Body
variable {D : Set ℂ} (h : Body D)

include h in
theorem nonzero {z : ℂ} (hz : z ∈ frontier D) : z ≠ 0 := by
  rintro rfl
  exact hz.2 (mem_interior_iff_mem_nhds.mpr h.origin)

def point (D : Set ℂ) (u : Circle) : ℂ := (gauge D (u : ℂ))⁻¹ • (u : ℂ)

include h

theorem point_mem (u : Circle) : point D u ∈ frontier D := h.ray u.coe_ne_zero

theorem point_continuous : Continuous (point D) := by
  have hc : Continuous fun u : Circle => (u : ℂ) := continuous_subtype_val
  exact (((continuous_gauge h.convex h.origin).comp hc).inv₀
    fun u => (h.pos u.coe_ne_zero).ne').smul hc

theorem direction_point (u : Circle) :
    direction (point D u) (h.nonzero (h.point_mem u)) = u := by
  apply Circle.coe_injective
  change ‖point D u‖⁻¹ • point D u = (u : ℂ)
  have hp := h.pos u.coe_ne_zero
  unfold point
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), Circle.norm_coe, mul_one,
    inv_inv, smul_inv_smul₀ hp.ne']

theorem point_direction {z : ℂ} (hz : z ∈ frontier D) :
    point D (direction z (h.nonzero hz)) = z := by
  have hp := norm_pos_iff.mpr (h.nonzero hz)
  change (gauge D (‖z‖⁻¹ • z))⁻¹ • ‖z‖⁻¹ • z = z
  rw [gauge_smul_of_nonneg (inv_pos.mpr hp).le, smul_eq_mul,
    (gauge_eq_one_iff_mem_frontier h.convex h.origin).mpr hz, mul_one,
    inv_inv, smul_inv_smul₀ hp.ne']

/-- A continuous self-map of a convex disc has a fixed point. A fixed-point-free
map would give a single real argument for its displacement on the whole disc. -/
theorem fixedPoint {g : ℂ → ℂ} (hc : ContinuousOn g D) (hm : MapsTo g D D) :
    ∃ z ∈ D, g z = z := by
  by_contra! nf
  let o : D := ⟨0, mem_of_mem_nhds h.origin⟩
  let _ : Nonempty D := ⟨o⟩
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp h.compact
  let _ : ContractibleSpace D := h.convex.contractibleSpace ⟨0, o.property⟩
  let _ : LocallyPathConnectedSpace D := h.convex.locallyPathConnectedSpace ℂ
  let d := fun z : D => g z - z
  have cd : Continuous d := hc.domRestrict.sub continuous_subtype_val
  have nd (z : D) : d z ≠ 0 := sub_ne_zero.mpr (nf z z.property)
  obtain ⟨F, hF⟩ := angleLift _ (direction_continuous cd nd) o
  let b : ℝ → D := fun t =>
    ⟨point D (Circle.exp t), h.compact.isClosed.frontier_subset (h.point_mem _)⟩
  have cb : Continuous b := (h.point_continuous.comp Circle.exp.continuous).subtype_mk _
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty F.continuous.continuousOn
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMaxOn univ_nonempty F.continuous.continuousOn
  have cv : Continuous fun t => F (b t) - t := (F.continuous.comp cb).sub continuous_id
  obtain ⟨t, ht⟩ := intermediate_value_univ (F y) (F x) cv
    (show (0 : ℝ) ∈ Icc (F (b (F y)) - F y) (F (b (F x)) - F x) from
      ⟨sub_nonpos.mpr (hy (mem_univ _)), sub_nonneg.mpr (hx (mem_univ _))⟩)
  have he := hF (b t)
  rw [sub_eq_zero.mp ht] at he
  have eq : g (b t) = ((gauge D (Circle.exp t : ℂ))⁻¹ + ‖d (b t)‖) • (Circle.exp t : ℂ) := by
    rw [add_smul]
    change g (b t) = (b t : ℂ) + ‖d (b t)‖ • (Circle.exp t : ℂ)
    rw [he, reconstruct]
    exact (add_sub_cancel _ _).symm
  have le : gauge D (g (b t)) ≤ 1 :=
    (gauge_le_one_iff_mem_closure h.convex h.origin).2 (subset_closure (hm (b t).property))
  have hp := h.pos (Circle.exp t).coe_ne_zero
  have hn := norm_pos_iff.mpr (nd (b t))
  rw [eq, gauge_smul_of_nonneg (add_pos (inv_pos.mpr hp) hn).le, smul_eq_mul,
    add_mul, inv_mul_cancel₀ hp.ne'] at le
  linarith [mul_pos hn hp]

end Body
end Auerbach
