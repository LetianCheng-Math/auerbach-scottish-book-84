import Auerbach.Patching
import Auerbach.Equator

/-! A hemisphere is a retract of a square. -/
noncomputable section
open Set Function unitInterval
namespace Auerbach

private theorem retractSquare :
    ∃ (p : I × I → Hemisphere) (j : Hemisphere → I × I),
      Continuous p ∧ Continuous j ∧ LeftInverse p j := by
  have lo (z : ℂ) : 0 < max 1 ‖z‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let clip : ℂ → Hemisphere := fun z => ⟨(max 1 ‖z‖)⁻¹ • z, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lo z)),
      inv_mul_le_iff₀ (lo z), mul_one]
    exact le_max_right _ _⟩
  have cc : Continuous clip :=
    (((continuous_const.max continuous_id.norm).inv₀ fun z => (lo z).ne').smul continuous_id).subtype_mk _
  let a : I × I → ℂ := fun x => ⟨2 * x.1 - 1, 2 * x.2 - 1⟩
  have ca : Continuous a := by
    have e : a = fun x => ((2 * (x.1 : ℝ) - 1 : ℝ) : ℂ) +
        ((2 * (x.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I := by
      funext x
      exact (Complex.re_add_im (a x)).symm
    rw [e]
    fun_prop
  have bound (x : ℝ) (hx : |x| ≤ 1) : (x + 1) / 2 ∈ I := by
    rw [abs_le] at hx
    constructor <;> linarith
  let j : Hemisphere → I × I := fun z =>
    (⟨((z : ℂ).re + 1) / 2, bound _ ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp z.2))⟩,
     ⟨((z : ℂ).im + 1) / 2, bound _ ((Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp z.2))⟩)
  have cj : Continuous j := by unfold j; fun_prop
  refine ⟨clip ∘ a, j, cc.comp ca, cj, fun z => ?_⟩
  have eq : a (j z) = z := by apply Complex.ext <;> dsimp [a, j] <;> ring
  rw [comp_apply, eq]
  apply Subtype.ext
  change (max 1 ‖(z : ℂ)‖)⁻¹ • (z : ℂ) = (z : ℂ)
  rw [max_eq_left (mem_closedBall_zero_iff.mp z.2), inv_one, one_smul]

theorem hemisphereCharts {A : Hemisphere → Set Chart} (ha : Stable A) (hl : LocalCharts A) :
    ∃ F : Hemisphere → Chart, (∀ x, F x ∈ A x) ∧
      Continuous (fun p : Hemisphere × Circle => F p.1 p.2) ∧
      Continuous (fun p : Hemisphere × Circle => (F p.1).symm p.2) := by
  obtain ⟨p, j, cp, cj, e⟩ := retractSquare
  have h : LocalCharts (A ∘ p) := by
    intro x
    obtain ⟨U, hu, hx, f, hf, af⟩ := hl (p x)
    exact ⟨p ⁻¹' U, hu.preimage cp, hx, f ∘ p, hf.comp cp (fun _ h => h), fun _ h => af _ h⟩
  obtain ⟨F, hf, af⟩ := squareCharts (fun x y => ha (p x) (p y)) h
  have hj : JointOn univ (F ∘ j) := hf.comp cj (mapsTo_univ _ _)
  refine ⟨F ∘ j, fun x => ?_, ?_⟩
  · have := af (j x) trivial
    simpa only [comp_apply, e x] using this
  · simpa only [JointOn, univ_prod_univ, continuousOn_univ] using hj

end Auerbach
