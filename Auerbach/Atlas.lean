import Auerbach.Hemisphere
import Auerbach.Main

/-! From local identifications to the ellipsoid theorem. -/
noncomputable section
open Set Function Module
namespace Auerbach

/-- The radial boundary map comparing two charts in oriented tangent frames,
normalized by its value at the base of the equator. -/
def comparison (t : unitInterval) (n s n₀ s₀ : Chart) (u : Circle) : Circle :=
  s.symm (turn t ^ 2 * n (n₀.symm (s₀ u)))

/-- Local chart data for a single model D. No global section, winding hypothesis,
fixed point, or conic is part of these data. The last field is pointwise in t. -/
structure Atlas (D : Set ℂ) where
  body : Body D
  N : Hemisphere → Set Chart
  S : Hemisphere → Set Chart
  stableN : Stable N
  stableS : Stable S
  localN : LocalCharts N
  localS : LocalCharts S
  projective : ∀ t, ∀ n ∈ N (equator t), ∀ s ∈ S (equator t),
    ∀ n₀ ∈ N (equator 0), ∀ s₀ ∈ S (equator 0),
    ∃ g, Symmetry D g ∧ ∀ u, g (Body.point D u) = Body.point D (comparison t n s n₀ s₀ u)

namespace Atlas
variable {D : Set ℂ} (a : Atlas D)
include a

theorem frames : Nonempty (Frames D) := by
  obtain ⟨N, hn, cn, _⟩ := hemisphereCharts a.stableN a.localN
  obtain ⟨S, hs, cs, ci⟩ := hemisphereCharts a.stableS a.localS
  let p := (N (equator 0)).symm ∘ S (equator 0)
  let r := fun t => comparison t (N (equator t)) (S (equator t)) (N (equator 0)) (S (equator 0))
  choose g hg he using fun t => a.projective t _ (hn _) _ (hs _) _ (hn _) _ (hs _)
  have rel (t : unitInterval) (u : Circle) : g t (Body.point D u) = Body.point D (r t u) := he t u
  have cr : Continuous fun v : unitInterval × Circle => r v.1 v.2 := by
    have ce := equator_continuous.comp (continuous_fst (Y := Circle))
    have ct : Continuous fun v : unitInterval × Circle => turn v.1 :=
      Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    have cp : Continuous p := (N (equator 0)).symm.continuous.comp (S (equator 0)).continuous
    exact ci.comp (ce.prodMk ((ct.pow 2).mul (cn.comp (ce.prodMk (cp.comp continuous_snd)))))
  let d := fun x : ↥(frontier D) => direction x (a.body.nonzero x.property)
  have cd : Continuous d := direction_continuous continuous_subtype_val _
  have act (t : unitInterval) (z : ℂ) (hz : z ∈ frontier D) :
      g t z = Body.point D (r t (d ⟨z, hz⟩)) := by
    rw [← rel, show Body.point D (d ⟨z, hz⟩) = z from a.body.point_direction hz]
  have cg : Continuous fun v : unitInterval × ↥(frontier D) => g v.1 v.2 := by
    have e : (fun v : unitInterval × ↥(frontier D) => g v.1 v.2) =
        fun v => Body.point D (r v.1 (d v.2)) := funext fun v => act _ _ v.2.property
    rw [e]
    exact a.body.point_continuous.comp (cr.comp (continuous_fst.prodMk (cd.comp continuous_snd)))
  have start (u : Circle) : r 0 u = u := by simp [r, comparison, turn]
  have last (u : Circle) : r 1 u = u := by simp [r, comparison, turn, equator_closed]
  let l : DiscLoop D :=
    ⟨a.body, g, hg, cg,
      fun z hz => by rw [act 0 z hz, start]; exact a.body.point_direction hz,
      fun z hz => by rw [act 1 z hz, last]; exact a.body.point_direction hz⟩
  have normalized (t : unitInterval) : l.act t 1 = r t 1 := l.point_inj ((l.semi t 1).trans (rel t 1))
  refine ⟨⟨l, fun x => N x (p 1), fun v => S v.1 v.2,
    cn.comp (continuous_id.prodMk continuous_const), cs, fun t => ?_⟩⟩
  rw [normalized]
  exact (S (equator t)).apply_symm_apply _

theorem ellipse : Ellipsoid D := a.frames.elim fun f => f.ellipse

end Atlas

/-- Reduction of the section theorem to compatible local projective charts in
one three-dimensional subspace. The atlas is supplied as a separate geometric input. -/
theorem ellipsoidOfLocalCharts {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {D : Set ℂ}
    (dim : 2 ≤ finrank ℝ E) (compact : IsCompact K) (convex : Convex ℝ K)
    (o : E) (inside : o ∈ interior K) (a : Atlas D)
    (charts : ∀ P : Submodule ℝ E, finrank ℝ P = 2 → SectionToModel K o P D) :
    Ellipsoid K := by
  obtain ⟨f⟩ := a.frames
  exact ellipsoidOfFrames dim compact convex o inside f charts

end Auerbach
