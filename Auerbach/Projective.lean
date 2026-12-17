import Auerbach.Rigidity
import Auerbach.Disc

/-! Move an interior fixed point to zero. The given projectivities can move zero. -/
noncomputable section
open Set Function Topology
namespace Auerbach

/-- The affine-chart data used from a disc automorphism. -/
structure Symmetry (D : Set ℂ) (g : ℂ → ℂ) : Prop where
  maps : MapsTo g D D
  boundary : MapsTo g (frontier D) (frontier D)
  injective : InjOn g (frontier D)
  fraction : ∃ (M : ℂ →ₗ[ℝ] ℂ) (b : ℂ) (l : ℂ →ₗ[ℝ] ℝ) (c : ℝ),
    ∀ z ∈ D, 0 < c + l z ∧ g z = (c + l z)⁻¹ • (M z + b)

def shift (D : Set ℂ) (p : ℂ) := (fun x => x + p) ⁻¹' D

theorem shift_frontier {D : Set ℂ} {p x : ℂ} :
    x ∈ frontier (shift D p) ↔ x + p ∈ frontier D := by
  change x ∈ frontier ((Homeomorph.addRight p) ⁻¹' D) ↔ _
  rw [← Homeomorph.preimage_frontier]
  rfl

theorem shift_interior {D : Set ℂ} {p x : ℂ} :
    x ∈ interior (shift D p) ↔ x + p ∈ interior D := by
  change x ∈ interior ((Homeomorph.addRight p) ⁻¹' D) ↔ _
  rw [← Homeomorph.preimage_interior]
  rfl

variable {D : Set ℂ} {g : ℂ → ℂ}

theorem Symmetry.recenter (h : Body D) (s : Symmetry D g) (ap : AperiodicOn g (frontier D)) :
    ∃ (p : ℂ) (f : ℂ → ℂ), Nonempty (PointedAction (shift D p) f) ∧
      AperiodicOn f (frontier (shift D p)) := by
  obtain ⟨M, b, l, c, data⟩ := s.fraction
  have cg : ContinuousOn g D := by
    have cl := l.continuous_of_finiteDimensional
    have cm := M.continuous_of_finiteDimensional
    exact (((continuous_const.add cl).continuousOn.inv₀
      (fun x hx => (data x hx).1.ne')).smul
      (cm.add continuous_const).continuousOn).congr (fun x hx => (data x hx).2)
  obtain ⟨p, hp, fixp⟩ := h.fixedPoint cg s.maps
  have intp : p ∈ interior D := by
    by_contra outside
    have hf : p ∈ frontier D := by rw [h.compact.isClosed.frontier_eq]; exact ⟨hp, outside⟩
    exact ap p hf 1 one_pos fixp
  have hd : Body (shift D p) :=
    ⟨(Homeomorph.addRight p).isCompact_preimage.mpr h.compact, h.convex.translate_preimage_left p,
      mem_interior_iff_mem_nhds.mp (shift_interior.mpr (by simpa using intp))⟩
  let f := fun z => g (z + p) - p
  have bd : MapsTo f (frontier (shift D p)) (frontier (shift D p)) := by
    intro z hz
    apply shift_frontier.mpr
    simpa [f] using s.boundary (shift_frontier.mp hz)
  have semi : Semiconj (fun z => z + p) f g := fun z => sub_add_cancel _ _
  have af : AperiodicOn f (frontier (shift D p)) := by
    intro z hz n hn e
    apply ap _ (shift_frontier.mp hz) n hn
    exact ((semi.iterate_right n) z).symm.trans (congrArg (fun y => y + p) e)
  let d := c + l p
  have dp : 0 < d := (data p hp).1
  have eqp : d • p = M p + b := by
    have e : p = d⁻¹ • (M p + b) := fixp.symm.trans (data p hp).2
    exact (congrArg (fun y => d • y) e).trans (smul_inv_smul₀ dp.ne' _)
  let m := d⁻¹ • l
  let A := d⁻¹ • (M - l.smulRight p)
  have denom (z : ℂ) : 1 + m z = (c + l (z + p)) / d := by
    change 1 + d⁻¹ * l z = _
    rw [map_add, inv_mul_eq_div, ← div_self dp.ne', ← add_div]
    unfold d
    ring
  have pos (z : ℂ) (hz : z ∈ frontier (shift D p)) : 0 < 1 + m z := by
    rw [denom]
    exact div_pos (data _ (h.compact.isClosed.frontier_subset (shift_frontier.mp hz))).1 dp
  have formula (z : ℂ) (hz : z ∈ frontier (shift D p)) : f z = (1 + m z)⁻¹ • A z := by
    obtain ⟨hn, he⟩ := data _ (h.compact.isClosed.frontier_subset (shift_frontier.mp hz))
    change g (z + p) - p = (1 + m z)⁻¹ • d⁻¹ • (M z - l z • p)
    rw [he, denom, inv_div, smul_smul,
      show d / (c + l (z + p)) * d⁻¹ = (c + l (z + p))⁻¹ by field_simp]
    apply smul_right_injective ℂ hn.ne'
    dsimp only
    rw [smul_sub, smul_inv_smul₀ hn.ne', smul_inv_smul₀ hn.ne', map_add, map_add,
      show c + (l z + l p) = l z + d by unfold d; ring, add_smul, eqp]
    abel
  have inj : Injective A := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra nz
    have mem := hd.ray nz
    exact hd.nonzero (bd mem) (by rw [formula _ mem, map_smul A, hz, smul_zero, smul_zero])
  exact ⟨p, f, ⟨⟨hd, LinearEquiv.ofInjectiveEndo A inj, m, pos, formula, bd⟩⟩, af⟩

end Auerbach
