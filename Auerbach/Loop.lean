import Auerbach.Lift
import Auerbach.Conic

/-! The loop lemma, from the boundary winding condition to the affine disc. -/
noncomputable section
open Set Function
namespace Auerbach

/-- A based loop in the projective automorphism group of a convex disc.
Joint continuity is only needed on the boundary. -/
structure DiscLoop (D : Set ℂ) where
  body : Body D
  g : unitInterval → ℂ → ℂ
  symm : ∀ t, Symmetry D (g t)
  cont : Continuous fun p : unitInterval × ↥(frontier D) => g p.1 p.2
  start : ∀ z ∈ frontier D, g 0 z = z
  finish : ∀ z ∈ frontier D, g 1 z = z

namespace DiscLoop
variable {D : Set ℂ} (s : DiscLoop D)

def act (t : unitInterval) (u : Circle) : Circle :=
  direction (s.g t (Body.point D u))
    (s.body.nonzero ((s.symm t).boundary (s.body.point_mem u)))

theorem act_continuous : Continuous fun p : unitInterval × Circle => s.act p.1 p.2 :=
  direction_continuous (s.cont.comp (continuous_fst.prodMk
    ((s.body.point_continuous.comp continuous_snd).subtype_mk (fun p => s.body.point_mem p.2)))) _

theorem semi (t : unitInterval) : Semiconj (Body.point D) (s.act t) (s.g t) :=
  fun u => s.body.point_direction ((s.symm t).boundary (s.body.point_mem u))

include s in
theorem point_inj : Injective (Body.point D) := by
  intro u v e
  exact (s.body.direction_point u).symm.trans
    ((show direction _ _ = direction _ _ by
      exact congrArg (fun z : ↥(frontier D) => direction z (s.body.nonzero z.property))
        (show (⟨Body.point D u, s.body.point_mem u⟩ : ↥(frontier D)) =
          ⟨Body.point D v, s.body.point_mem v⟩ from Subtype.ext e)).trans (s.body.direction_point v))

theorem act_inj (t : unitInterval) : Injective (s.act t) := by
  intro u v e
  apply s.point_inj
  apply (s.symm t).injective (s.body.point_mem u) (s.body.point_mem v)
  rw [← s.semi t u, ← s.semi t v, e]

theorem aperiodic (hw : Winds fun t => s.act t 1) :
    ∃ t, AperiodicOn (s.g t) (frontier D) := by
  have init (u : Circle) : s.act 0 u = u :=
    s.point_inj ((s.semi 0 u).trans (s.start _ (s.body.point_mem u)))
  have last : s.act 1 1 = 1 :=
    s.point_inj ((s.semi 1 1).trans (s.finish _ (s.body.point_mem 1)))
  obtain ⟨t, ht⟩ := circleAperiodic s.act s.act_continuous init last s.act_inj hw
  refine ⟨t, fun z hz n hn e => ?_⟩
  let u := direction z (s.body.nonzero hz)
  have eq : Body.point D u = z := s.body.point_direction hz
  apply ht u (mem_univ _) n hn
  apply s.point_inj
  rw [(s.semi t).iterate_right n u, eq, e]

/-- Lemma 4 in the paper. -/
theorem ellipse (hw : Winds fun t => s.act t 1) : Ellipsoid D := by
  obtain ⟨t, ht⟩ := s.aperiodic hw
  exact (s.symm t).discEllipse s.body ht

end DiscLoop
end Auerbach
