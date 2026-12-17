import Auerbach.Actions

/-! The family theorem in hemispherical coordinates. -/
noncomputable section
open Set Function Topology
namespace Auerbach

private def rotate (v : Circle) : Mat H :=
  (((LinearMap.mulLeft ℝ (v : ℂ)).comp (LinearMap.fst ℝ ℂ ℝ)).prod
    (LinearMap.snd ℝ ℂ ℝ)).toContinuousLinearMap

private theorem rotation (v : Circle) {D T : Set ℂ}
    (eq : ∀ z, gauge T ((v : ℂ) * z) = gauge D z) :
    ∃ a : Projector, Realizes a D T (fun u => v * u) := by
  have bij : Bijective (rotate v) := by
    constructor
    · intro z w e
      exact Prod.ext (mul_left_cancel₀ v.coe_ne_zero (congrArg Prod.fst e)) (show z.2 = w.2 by have h := congrArg Prod.snd e; exact h)
    · intro w
      exact ⟨((v : ℂ)⁻¹ * w.1, w.2), Prod.ext (mul_inv_cancel_left₀ v.coe_ne_zero _) rfl⟩
  refine ⟨(ContinuousLinearMap.isUnit_iff_bijective.mpr bij).unit, ?_, fun u => ?_⟩
  · change rotate v '' cone D = cone T
    have e (z : H) : rotate v z ∈ cone T ↔ z ∈ cone D := by
      change gauge T ((v : ℂ) * z.1) ≤ z.2 ↔ gauge D z.1 ≤ z.2
      rw [eq]
    ext w
    obtain ⟨z, rfl⟩ := bij.2 w
    rw [e]
    constructor
    · rintro ⟨u, hu, es⟩
      exact bij.1 es ▸ hu
    · exact fun hz => ⟨z, hz, rfl⟩
  · change (1 : ℝ)⁻¹ • ((v : ℂ) * Body.point D u) = Body.point T (v * u)
    rw [inv_one, one_smul]
    unfold Body.point
    rw [Circle.coe_mul, eq, mul_smul_comm]

/-- N and S are the two descriptions of the same family, with the frame change
given by the square of the equatorial coordinate. Pointwise identifications
with D are enough. They need not vary continuously. -/
theorem familyAtlas {D : Set ℂ} (d : Body D)
    (N S : Hemisphere → Set ℂ) (n : ∀ x, Body (N x)) (s : ∀ x, Body (S x))
    (nc : Continuous fun p : Hemisphere × ℂ => gauge (N p.1) p.2)
    (sc : Continuous fun p : Hemisphere × ℂ => gauge (S p.1) p.2)
    (no : ∀ x, ∃ a, Carries a D (N x)) (so : ∀ x, ∃ a, Carries a D (S x))
    (seam : ∀ (t : unitInterval) (z : ℂ),
      gauge (S (equator t)) (((turn t ^ 2 : Circle) : ℂ) * z) = gauge (N (equator t)) z) :
    Nonempty (Atlas D) := by
  let _ : LocallyPathConnectedSpace Hemisphere :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace ℂ
  refine ⟨⟨d, fun x => allowed D (N x), fun x => allowed D (S x),
    stableAllowed d n, stableAllowed d s, localAllowed d n nc no, localAllowed d s sc so, ?_⟩⟩
  rintro t f ⟨a, ha⟩ g ⟨b, hb⟩ f₀ ⟨a₀, ha₀⟩ g₀ ⟨b₀, hb₀⟩
  obtain ⟨c, hc⟩ := rotation _ (seam t)
  have zero : S (equator 0) = N (equator 0) := by
    ext z
    rw [(s _).mem_iff, (n _).mem_iff, show gauge (S (equator 0)) z = gauge (N (equator 0)) z by
      simpa [turn] using seam 0 z]
  rw [zero] at hb₀
  have k := hb₀.trans (ha₀.inv d (n _)) d (n _)
  have e := (((k.trans ha d d).trans hc d (n _)).trans (hb.inv d (s _)) d (s _))
  exact ⟨_, e.1.symmetry d, e.2⟩

end Auerbach
