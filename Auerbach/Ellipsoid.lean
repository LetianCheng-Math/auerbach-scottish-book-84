import Auerbach.Sections
import Mathlib.LinearAlgebra.QuadraticForm.Real
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Turn the global quadratic equation into an actual affine image of the unit ball. -/

noncomputable section
open Set Metric Module
namespace Auerbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Ellipsoid (K : Set E) : Prop :=
  ∃ e : E ≃ᵃ[ℝ] E, K = e '' closedBall 0 1 ∧ frontier K = e '' sphere 0 1

theorem planeThrough (dim : 2 ≤ finrank ℝ E) (x y : E) :
    ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧ x ∈ P ∧ y ∈ P := by
  classical
  have extend (n : ℕ) (S : Submodule ℝ E) (hn : finrank ℝ S + n = 2) :
      ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧ S ≤ P := by
    induction n generalizing S with
    | zero => exact ⟨S, hn, le_rfl⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := S.exists_of_finrank_lt (by omega)
      have nz : z ∉ S := by simpa using hz 1 one_ne_zero
      have z0 : z ≠ 0 := by rintro rfl; exact nz S.zero_mem
      let T := Submodule.span ℝ ({z} : Set E)
      have lt : S < S ⊔ T := lt_of_le_of_ne le_sup_left (by
        intro e
        exact nz (show z ∈ S from e.symm ▸
          (Submodule.mem_sup_right (S := S) (T := T) (Submodule.subset_span (by simp : z ∈ ({z} : Set E))))))
      have hu := S.finrank_add_le_finrank_add_finrank T
      have ht : finrank ℝ T = 1 := finrank_span_singleton z0
      have hl := Submodule.finrank_lt_finrank_of_lt lt
      obtain ⟨P, hp, sub⟩ := ih (S ⊔ T) (by omega)
      exact ⟨P, hp, lt.le.trans sub⟩
  let S := Submodule.span ℝ ({x,y} : Set E)
  have hS : finrank ℝ S ≤ 2 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_insert, Set.toFinset_singleton]
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨P, hp, sub⟩ := extend (2 - finrank ℝ S) S (by omega)
  exact ⟨P, hp, sub (Submodule.subset_span (by simp : x ∈ ({x,y} : Set E))),
    sub (Submodule.subset_span (by simp : y ∈ ({x,y} : Set E)))⟩

theorem euclideanForm (Q : QuadraticForm ℝ E) (hp : ∀ x, x ≠ 0 → 0 < Q x) :
    ∃ f : E ≃ₗ[ℝ] E, ∀ x, ‖f x‖ ^ 2 = Q x := by
  obtain ⟨w, hw, ⟨a⟩⟩ := Q.equivalent_one_zero_neg_one_weighted_sum_squared
  have ones (i : Fin (finrank ℝ E)) : w i = 1 := by
    let v : Fin (finrank ℝ E) → ℝ := Pi.single i 1
    have hv : v ≠ 0 := by
      intro h
      have := congrFun h i
      simp [v] at this
    have ha := hp (a.symm v) (by
      change a.toLinearEquiv.symm v ≠ 0
      exact (map_ne_zero_iff _ a.toLinearEquiv.symm.injective).2 hv)
    rw [a.symm.map_app] at ha
    simp [v, Pi.single_apply] at ha
    rcases hw i with e | e | e <;> linarith
  let b := (WithLp.linearEquiv 2 ℝ (Fin (finrank ℝ E) → ℝ)).symm
  let c := (stdOrthonormalBasis ℝ E).repr.symm
  refine ⟨(a.toLinearEquiv.trans b).trans c.toLinearEquiv, fun x => ?_⟩
  change ‖c (b (a x))‖ ^ 2 = Q x
  rw [c.norm_map, EuclideanSpace.norm_sq_eq, ← a.map_app x,
    QuadraticMap.weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ‖a x i‖ ^ 2 = w i • (a x i * a x i)
  rw [ones i, one_smul, Real.norm_eq_abs, sq_abs, sq]

theorem completeSquare (Q : QuadraticForm ℝ E) (L : E →ₗ[ℝ] ℝ)
    (hp : ∀ x, x ≠ 0 → 0 < Q x) :
    ∃ F : E ≃ᵃ[ℝ] E, ∀ x, (Q x + L x ≤ 1 ↔ ‖F x‖ ≤ 1) ∧
      (Q x + L x = 1 ↔ ‖F x‖ = 1) := by
  obtain ⟨f, hf⟩ := euclideanForm Q hp
  let := FiniteDimensional.complete ℝ E
  let v := (InnerProductSpace.toDual ℝ E).symm (L.comp f.symm.toLinearMap).toContinuousLinearMap
  have hv (x : E) : inner ℝ v (f x) = L x := by
    unfold v
    rw [InnerProductSpace.toDual_symm_apply]
    change L (f.symm (f x)) = L x
    rw [f.symm_apply_apply]
  let u := (1 / 2 : ℝ) • v
  let r := Real.sqrt (1 + ‖u‖ ^ 2)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have r2 : r ^ 2 = 1 + ‖u‖ ^ 2 := Real.sq_sqrt (by positivity)
  let g := LinearEquiv.smulOfNeZero ℝ E r⁻¹ (inv_ne_zero hr.ne')
  refine ⟨(f.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E u)).trans g.toAffineEquiv, fun x => ?_⟩
  have hn : ‖u + f x‖ ^ 2 = Q x + L x + ‖u‖ ^ 2 := by
    rw [norm_add_sq_real, hf, show inner ℝ u (f x) = (1 / 2 : ℝ) * L x by
      unfold u; rw [real_inner_smul_left, hv]]
    ring
  change (_ ↔ ‖r⁻¹ • (u + f x)‖ ≤ 1) ∧ (_ ↔ ‖r⁻¹ • (u + f x)‖ = 1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr, inv_mul_eq_div, div_eq_iff hr.ne', mul_one, one_mul,
    ← sq_le_sq₀ (norm_nonneg _) hr.le, ← sq_eq_sq₀ (norm_nonneg _) hr.le, hn, r2]
  simp

theorem ellipsoidOfConicSections {K : Set E} (h : Body K) (dim : 2 ≤ finrank ℝ E)
    (hc : ∀ P : Submodule ℝ E, finrank ℝ P = 2 → ConicOn K P) : Ellipsoid K := by
  obtain ⟨Q, L, hp, hk, hb⟩ := globalEquation h (by
    intro x y
    obtain ⟨P, d, hx, hy⟩ := planeThrough dim x y
    exact ⟨P, hx, hy, hc P d⟩)
  obtain ⟨F, hF⟩ := completeSquare Q L hp
  have image (S : Set E) (x : E) : x ∈ F.symm '' S ↔ F x ∈ S := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun hx => ⟨F x, hx, F.symm_apply_apply x⟩
  refine ⟨F.symm, ?_, ?_⟩
  · ext x
    rw [image, hk, mem_closedBall, dist_zero_right, (hF x).1]
  · ext x
    rw [image, hb, mem_sphere, dist_zero_right, (hF x).2]

end Auerbach
