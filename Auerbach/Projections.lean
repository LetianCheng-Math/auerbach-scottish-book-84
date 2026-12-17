import Auerbach.Support
import Auerbach.Atlas

/-! The projection version. Glue the odd and even parts of the support function. -/
noncomputable section
open Set Module Metric
namespace Auerbach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

theorem projectionSupport (P : Submodule ℝ E) (x : P) :
    support (P.orthogonalProjectionOnto '' K) x = support K (x : E) := by
  unfold support
  rw [image_image]
  have eq : (fun y : E => inner ℝ x (P.orthogonalProjectionOnto y)) = inner ℝ (x : E) := by
    funext y
    exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _
  rw [eq]

theorem ellipsoidOfEllipticProjections (dim : 2 ≤ finrank ℝ E) (hc : IsCompact K)
    (hn : K.Nonempty) (cv : Convex ℝ K)
    (ell : ∀ P : Submodule ℝ E, finrank ℝ P = 2 → Ellipsoid (P.orthogonalProjectionOnto '' K)) :
    Ellipsoid K := by
  let m := fun x => (support K x + support K (-x)) / 2
  let l := fun x => (support K x - support K (-x)) / 2
  have localEq (P : Submodule ℝ E) (d : finrank ℝ P = 2) :
      ∃ (T : E →ₗ[ℝ] P) (L : E →ₗ[ℝ] ℝ), ∀ x ∈ P,
        m x = ‖T x‖ ∧ l x = L x ∧ (x ≠ 0 → T x ≠ 0) := by
    obtain ⟨e, he, _⟩ := ell P d
    obtain ⟨B, hb⟩ := adjointEquiv e.linear
    let p := P.orthogonalProjectionOnto.toLinearMap
    let T := B.toLinearMap.comp p
    let L := ((innerₗ P) (e 0)).comp p
    have formula (x : E) (hx : x ∈ P) : support K x = ‖T x‖ + L x := by
      have px : p x = ⟨x, hx⟩ := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩
      have a := projectionSupport (K := K) P ⟨x, hx⟩
      rw [he, supportAffine, ← hb] at a
      change support K x = ‖B (p x)‖ + inner ℝ (e 0) (p x)
      rw [px]
      exact a.symm
    refine ⟨T, L, fun x hx => ?_⟩
    unfold m l
    rw [formula x hx, formula (-x) (P.neg_mem hx), map_neg, map_neg, norm_neg]
    refine ⟨by ring, by ring, fun h h0 => h ?_⟩
    have hp : p x = 0 := B.injective (show B (p x) = B 0 by rw [map_zero]; exact h0)
    rw [show p x = (⟨x, hx⟩ : P) from
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩] at hp
    exact congrArg Subtype.val hp
  obtain ⟨Q, L, hQ, hL⟩ := glue (q := fun x => m x ^ 2) (l := l) (by
    intro x y
    obtain ⟨P, d, hx, hy⟩ := planeThrough dim x y
    obtain ⟨T, M, eq⟩ := localEq P d
    refine ⟨P, (LinearMap.BilinMap.toQuadraticMap (innerₗ P)).comp T, M, hx, hy, fun z hz => ?_⟩
    refine ⟨?_, (eq z hz).2.1⟩
    change m z ^ 2 = inner ℝ (T z) (T z)
    rw [real_inner_self_eq_norm_sq, (eq z hz).1])
  have pos (x : E) (hx : x ≠ 0) : 0 < m x := by
    obtain ⟨P, d, h, _⟩ := planeThrough dim x x
    obtain ⟨T, _, eq⟩ := localEq P d
    rw [(eq x h).1]
    exact norm_pos_iff.mpr ((eq x h).2.2 hx)
  obtain ⟨B, hB⟩ := euclideanForm Q (fun x hx => (hQ x) ▸ sq_pos_of_pos (pos x hx))
  apply ellipsoidOfSupport hc hn cv B L
  intro x
  have nonneg : 0 ≤ m x := by
    obtain ⟨P, d, h, _⟩ := planeThrough dim x x
    obtain ⟨T, _, eq⟩ := localEq P d
    rw [(eq x h).1]
    exact norm_nonneg _
  have me := (sq_eq_sq₀ nonneg (norm_nonneg (B x))).mp ((hQ x).trans (hB x).symm)
  rw [← me, ← hL]
  unfold m l
  ring

/-- It suffices to have the same local chart data for the common model of the
projections. The distinguished point may be chosen separately in each shadow. -/
theorem projectionsOfLocalCharts {D : Set ℂ} (dim : 2 ≤ finrank ℝ E)
    (hc : IsCompact K) (hn : K.Nonempty) (cv : Convex ℝ K) (a : Atlas D)
    (charts : ∀ P : Submodule ℝ E, finrank ℝ P = 2 →
      ∃ o ∈ interior (P.orthogonalProjectionOnto '' K),
        SectionToModel (P.orthogonalProjectionOnto '' K) o ⊤ D) :
    Ellipsoid K := by
  apply ellipsoidOfEllipticProjections dim hc hn cv
  intro P d
  obtain ⟨o, ho, M, b, l, hb, hm⟩ := charts P d
  exact ellipsoidOfLocalCharts d.ge (hc.image P.orthogonalProjectionOnto.continuous)
    (cv.linear_image P.orthogonalProjectionOnto.toLinearMap) o ho a
    (fun _ _ => ⟨M, b, l, hb, fun x _ => hm x Submodule.mem_top⟩)

end Auerbach
