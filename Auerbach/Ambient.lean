import Auerbach.ScottishBook
import Mathlib.LinearAlgebra.Projectivization.Action

/-! The formulation with projectivities of the ambient projective space.
A homogeneous map of ambient sections restricts to an invertible plane map
because the rays through the boundary span the homogeneous plane. -/
noncomputable section
open Set Function Module Metric Topology
open scoped LinearAlgebra.Projectivization Pointwise
namespace Auerbach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affinePoint (x : E) : ℙ ℝ (E × ℝ) := Projectivization.mk ℝ (x, 1) (by simp)

/-- The action of a single invertible ambient matrix on the sets of projective points. -/
def AmbientEquivalent (S T : Set E) : Prop :=
  ∃ g : LinearMap.GeneralLinearGroup ℝ (E × ℝ),
    g • (affinePoint '' S) = affinePoint '' T

private theorem homogeneousExt {D : Set ℂ} (h : Body D) (F G : H →ₗ[ℝ] E)
    (same : ∀ z ∈ frontier D, F (liftPt z) = G (liftPt z)) : F = G := by
  have ray (z : ℂ) : F (z, gauge D z) = G (z, gauge D z) := by
    by_cases hz : z = 0
    · rw [hz, gauge_zero, show ((0 : ℂ), (0 : ℝ)) = (0 : H) by rfl, map_zero, map_zero]
    have eq : (z, gauge D z) = gauge D z • liftPt ((gauge D z)⁻¹ • z) :=
      Prod.ext (smul_inv_smul₀ (h.pos hz).ne' z).symm (mul_one _).symm
    rw [eq, map_smul, map_smul, same _ (h.ray hz)]
  have vert : F (liftPt 0) = G (liftPt 0) := by
    let c := gauge D 1 + gauge D (-1)
    have pos : 0 < c := add_pos_of_pos_of_nonneg (h.pos one_ne_zero) (gauge_nonneg _)
    have e := congrArg₂ (· + ·) (ray 1) (ray (-1))
    rw [← map_add, ← map_add, show ((1 : ℂ), gauge D 1) + (-1, gauge D (-1)) =
      c • liftPt 0 by ext <;> simp [liftPt, c], map_smul, map_smul] at e
    exact smul_right_injective E pos.ne' e
  apply LinearMap.ext
  rintro ⟨z, r⟩
  rw [show (z, r) = (z, gauge D z) + (r - gauge D z) • liftPt 0 by
    apply Prod.ext <;> simp [liftPt], map_add, map_add, map_smul, map_smul, ray, vert]

private def chart (o : E) (i : ℂ →ₗ[ℝ] E) : H →ₗ[ℝ] E × ℝ :=
  ((i.comp (LinearMap.fst ℝ ℂ ℝ)) + (LinearMap.snd ℝ ℂ ℝ).smulRight o).prod
    (LinearMap.snd ℝ ℂ ℝ)

private theorem chart_one (o : E) (i : ℂ →ₗ[ℝ] E) (z : ℂ) :
    chart o i (liftPt z) = (o + i z, (1 : ℝ)) := by
  change (i z + (1 : ℝ) • o, (1 : ℝ)) = _
  rw [one_smul, add_comm]

private theorem chart_inj (o : E) {i : ℂ →ₗ[ℝ] E} (hi : Injective i) :
    Injective (chart o i) := by
  intro u v h
  have ht : u.2 = v.2 := by have eq := congrArg Prod.snd h; exact eq
  have e : i u.1 + u.2 • o = i v.1 + v.2 • o := congrArg Prod.fst h
  rw [ht] at e
  exact Prod.ext (hi (add_right_cancel e)) ht

private theorem restrictMatrix {D T : Set ℂ} (d : Body D) (o : E)
    {i j : ℂ →ₗ[ℝ] E} (hi : Injective i) (hj : Injective j)
    (g : LinearMap.GeneralLinearGroup ℝ (E × ℝ))
    (fw : ∀ z ∈ frontier D, ∃ w ∈ T, g • affinePoint (o + i z) = affinePoint (o + j w))
    (bw : ∀ w ∈ T, ∃ z ∈ frontier D, g • affinePoint (o + i z) = affinePoint (o + j w)) :
    ProjectivelyEquivalent (frontier D) T := by
  let F := g.toLinearEquiv.toLinearMap.comp (chart o i)
  have inj : Injective F := g.toLinearEquiv.injective.comp (chart_inj o hi)
  have scale (z w : ℂ) (he : g • affinePoint (o + i z) = affinePoint (o + j w)) :
      ∃ r : ℝ, F (liftPt z) = r • chart o j (liftPt w) := by
    rw [affinePoint, affinePoint, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at he
    obtain ⟨r, hr⟩ := he
    refine ⟨r, ?_⟩
    unfold F
    rw [LinearMap.comp_apply, chart_one, chart_one]
    exact hr.symm
  obtain ⟨B, hb⟩ := (chart o j).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (chart_inj o hj))
  have left (v : H) : B (chart o j v) = v := DFunLike.congr_fun hb v
  let A := B.comp F
  have eq : (chart o j).comp A = F := by
    apply homogeneousExt d
    intro z hz
    obtain ⟨w, _, he⟩ := fw z hz
    obtain ⟨r, hr⟩ := scale z w he
    change chart o j (B (F (liftPt z))) = F (liftPt z)
    rw [hr, map_smul, left, map_smul]
  have ai : Injective A := by
    intro x y e
    apply inj
    rw [← eq]
    exact congrArg (chart o j) e
  have bij : Bijective A.toContinuousLinearMap :=
    ⟨ai, (LinearMap.injective_iff_surjective (f := A)).mp ai⟩
  let a := (ContinuousLinearMap.isUnit_iff_bijective.mpr bij).unit
  have affine (z w : ℂ) (he : g • affinePoint (o + i z) = affinePoint (o + j w)) :
      height a z ≠ 0 ∧ project a z = w := by
    obtain ⟨r, hr⟩ := scale z w he
    have hz : r ≠ 0 := by
      intro h
      rw [h, zero_smul, ← F.map_zero] at hr
      exact one_ne_zero (show (1 : ℝ) = 0 from congrArg Prod.snd (inj hr))
    have e : (a : Mat H) (liftPt z) = r • liftPt w := by
      change B (F (liftPt z)) = _
      rw [hr, map_smul, left]
    have ht : height a z = r := by
      rw [height, e]
      exact mul_one _
    rw [project, ht, e]
    exact ⟨hz, inv_smul_smul₀ hz w⟩
  refine ⟨a, ?_, Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨w, _, he⟩ := fw z hz
    exact (affine z w he).1
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨w, hw, he⟩ := fw z hz
    rwa [(affine z w he).2]
  · intro w hw
    obtain ⟨z, hz, he⟩ := bw w hw
    exact ⟨z, hz, (affine z w he).2⟩

private theorem planeImage (K : Set E) (o : E) (i : ℂ →ₗ[ℝ] E) :
    frontier K ∩ (AffineSubspace.mk' o i.range : Set E) =
      (fun z => o + i z) '' {z | o + i z ∈ frontier K} := by
  ext y
  change y ∈ frontier K ∧ y ∈ AffineSubspace.mk' o i.range ↔ _
  rw [AffineSubspace.mem_mk', vsub_eq_sub]
  constructor
  · rintro ⟨hy, z, hz⟩
    have e : o + i z = y := by rw [hz, add_sub_cancel]
    exact ⟨z, show o + i z ∈ frontier K from e.symm ▸ hy, e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨hz, z, (add_sub_cancel_left o (i z)).symm⟩

end Auerbach

namespace Auerbach
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}

omit [FiniteDimensional ℝ E] in
theorem sectionsOfAmbient (compact : IsCompact K) (convex : Convex ℝ K)
    (o : E) (inside : o ∈ interior K)
    (same : ∀ P Q : Submodule ℝ E, finrank ℝ P = 2 → finrank ℝ Q = 2 →
      AmbientEquivalent (frontier K ∩ (AffineSubspace.mk' o P : Set E))
        (frontier K ∩ (AffineSubspace.mk' o Q : Set E))) : EquivalentSections K o := by
  intro i j hi hj
  obtain ⟨g, eq⟩ := same i.range j.range
    ((LinearMap.finrank_range_of_inj hi).trans Complex.finrank_real_complex)
    ((LinearMap.finrank_range_of_inj hj).trans Complex.finrank_real_complex)
  rw [planeImage, planeImage, image_image, image_image] at eq
  let A := Homeomorph.addLeft o
  have h : Body (A ⁻¹' K) := by
    refine ⟨A.isCompact_preimage.mpr compact, convex.translate_preimage_right _, ?_⟩
    rw [← mem_interior_iff_mem_nhds, ← A.preimage_interior]
    change o + 0 ∈ interior K
    rwa [add_zero]
  have e : {z | o + i z ∈ frontier K} = frontier (i ⁻¹' (A ⁻¹' K)) := by
    ext z
    rw [planeFrontier h hi, ← A.preimage_frontier]
    rfl
  rw [e] at eq ⊢
  apply restrictMatrix (h.plane hi) o hi hj g
  · intro z hz
    have m : g • affinePoint (o + i z) ∈ (fun w => affinePoint (o + j w)) ''
        {w | o + j w ∈ frontier K} := by
      rw [← eq, mem_smul_set]
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, he⟩ := m
    exact ⟨w, hw, he.symm⟩
  · intro w hw
    have m : affinePoint (o + j w) ∈ (fun v => affinePoint (o + j v)) ''
        {v | o + j v ∈ frontier K} := ⟨w, hw, rfl⟩
    rw [← eq, mem_smul_set] at m
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := m
    exact ⟨z, hz, he⟩

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Scottish Book 84 with the sections as subsets of ambient three-space,
using the projective action of GL(4, ℝ) on homogeneous coordinates. -/
theorem scottish_book_84_ambient (K : Set ℝ³) (o : ℝ³) (cv : Convex ℝ K)
    (hc : IsCompact K) (ho : o ∈ interior K)
    (same : ∀ P Q : Submodule ℝ ℝ³, finrank ℝ P = 2 → finrank ℝ Q = 2 →
      AmbientEquivalent (frontier K ∩ (AffineSubspace.mk' o P : Set ℝ³))
        (frontier K ∩ (AffineSubspace.mk' o Q : Set ℝ³))) :
    ∃ f : ℝ³ ≃ᵃ[ℝ] ℝ³, frontier K = f '' sphere 0 1 :=
  scottish_book_84 K o cv hc ho (sectionsOfAmbient hc cv o ho same)

end Auerbach
