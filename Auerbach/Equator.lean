import Auerbach.Loop

/-! In oriented stereographic frames the tangent planes have transition of degree two.
The following argument needs the northern frame at just one boundary point. -/
noncomputable section
open Set Function Real Metric
namespace Auerbach

abbrev Hemisphere := ↥(closedBall (0 : ℂ) 1)

def equator (t : unitInterval) : Hemisphere :=
  ⟨(turn t : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le⟩

theorem equator_continuous : Continuous equator :=
  (continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_subtype_val.mul continuous_const))).subtype_mk _

theorem equator_closed : equator 0 = equator 1 := by
  apply Subtype.ext
  simp [equator, turn]

/-- A closed argument along the equator would force a nonzero two-turn increment
to vanish. This is the relevant tangent-field obstruction in coordinates. -/
theorem equatorWinds (N : Hemisphere → Circle) (S : Hemisphere × Circle → Circle)
    (cn : Continuous N) (cs : Continuous S)
    (u : unitInterval → Circle)
    (compat : ∀ t, S (equator t, u t) = turn t ^ 2 * N (equator t)) :
    Winds u := by
  intro f cf hf closed
  let _ : ContractibleSpace Hemisphere :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
  let _ : LocallyPathConnectedSpace Hemisphere :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace ℂ
  obtain ⟨a, ha⟩ := angleLift N cn (equator 0)
  let G : Hemisphere × ℝ → Circle := fun p => S (p.1, Circle.exp p.2)
  have cg : Continuous G := cs.comp (continuous_fst.prodMk (Circle.exp.continuous.comp continuous_snd))
  obtain ⟨b, hb⟩ := angleLift G cg (equator 0, 0)
  let d := fun t : unitInterval =>
    b (equator t, f t) - (t * (2 * π) + t * (2 * π) + a (equator t))
  have cd : Continuous d := by
    have ct : Continuous fun t : unitInterval => (t : ℝ) * (2 * π) :=
      continuous_subtype_val.mul continuous_const
    exact (b.continuous.comp (equator_continuous.prodMk cf)).sub
      ((ct.add ct).add (a.continuous.comp equator_continuous))
  have ed (t : unitInterval) : Circle.exp (d t) = 1 := by
    unfold d
    rw [Circle.exp_sub, hb, Circle.exp_add, Circle.exp_add, ha]
    unfold G
    dsimp only
    rw [hf, compat, sq, turn, div_self']
  have e := Circle.isCoveringMap_exp.const_of_comp cd (fun t v => (ed t).trans (ed v).symm) 0 1
  unfold d at e
  rw [closed, equator_closed, show ((0 : unitInterval) : ℝ) = 0 by rfl,
    show ((1 : unitInterval) : ℝ) = 1 by rfl] at e
  linarith [Real.pi_pos]

/-- Normalized boundary data of two continuous hemispherical identifications.
The common base-point adjustment is built into the based transition loop. -/
structure Frames (D : Set ℂ) where
  transition : DiscLoop D
  north : Hemisphere → Circle
  south : Hemisphere × Circle → Circle
  cn : Continuous north
  cs : Continuous south
  compat : ∀ t : unitInterval,
    south (equator t, transition.act t 1) = turn t ^ 2 * north (equator t)

namespace Frames
variable {D : Set ℂ} (f : Frames D)
include f

theorem winds : Winds fun t => f.transition.act t 1 :=
  equatorWinds f.north f.south f.cn f.cs _ f.compat

theorem equation :
    ∃ (Q : QuadraticForm ℝ ℂ) (L : ℂ →ₗ[ℝ] ℝ), ∀ z ∈ frontier D, Q z + L z = 1 := by
  obtain ⟨t, ht⟩ := f.transition.aperiodic f.winds
  exact (f.transition.symm t).equation f.transition.body ht

theorem ellipse : Ellipsoid D := f.transition.ellipse f.winds

end Frames
end Auerbach
