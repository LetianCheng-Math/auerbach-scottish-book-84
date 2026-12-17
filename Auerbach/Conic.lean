import Auerbach.Projective
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Pull back the conic equation after recentering, including its constant term. -/

noncomputable section
open Set Function QuadraticMap
namespace Auerbach

variable {D : Set ℂ} {g : ℂ → ℂ}

theorem Symmetry.equation (h : Body D) (s : Symmetry D g) (ap : AperiodicOn g (frontier D)) :
    ∃ (Q : QuadraticForm ℝ ℂ) (L : ℂ →ₗ[ℝ] ℝ), ∀ z ∈ frontier D, Q z + L z = 1 := by
  obtain ⟨p, f, ⟨a⟩, af⟩ := s.recenter h ap
  obtain ⟨B, L, c, formula⟩ := a.gaugeFormula af
  let r := Complex.reLm.comp B.toLinearMap
  let i := Complex.imLm.comp B.toLinearMap
  let Q := (c ^ 2) • (linMulLin r r + linMulLin i i) - linMulLin L L
  have qe (x : ℂ) : Q x = (‖B x‖ * c) ^ 2 - L x ^ 2 := by
    change c ^ 2 * ((B x).re * (B x).re + (B x).im * (B x).im) - L x * L x = _
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have fac (x : ℂ) : Q x + 2 * L x - 1 =
      (gauge (shift D p) x - 1) * (gauge (shift D p) (-x) + 1) := by
    rw [qe, formula, formula, map_neg, map_neg, norm_neg]
    ring
  let d := 1 - (Q (-p) + 2 * L (-p))
  have dp : 0 < d := by
    have inside : -p ∈ interior (shift D p) :=
      shift_interior.mpr (by rw [neg_add_cancel]; exact mem_interior_iff_mem_nhds.mpr h.origin)
    have lt := (gauge_lt_one_iff_mem_interior a.body.convex a.body.origin).mpr inside
    have neg := mul_neg_of_neg_of_pos (sub_neg.mpr lt)
      (add_pos_of_nonneg_of_pos (gauge_nonneg (s := shift D p) (- -p)) one_pos)
    rw [← fac] at neg
    unfold d
    linarith
  refine ⟨d⁻¹ • Q, d⁻¹ • (Q.polarBilin (-p) + (2 : ℝ) • L), fun z hz => ?_⟩
  have mem : -p + z ∈ frontier (shift D p) := shift_frontier.mpr (by
    rwa [add_comm (-p), add_assoc, neg_add_cancel, add_zero])
  have e := fac (-p + z)
  rw [(gauge_eq_one_iff_mem_frontier a.body.convex a.body.origin).mpr mem,
    sub_self, zero_mul, QuadraticMap.map_add Q, map_add] at e
  change d⁻¹ * Q z + d⁻¹ * (polar Q (-p) z + 2 * L z) = 1
  rw [← mul_add, inv_mul_eq_div, div_eq_iff dp.ne', one_mul]
  unfold d
  linarith

theorem Symmetry.discEllipse (h : Body D) (s : Symmetry D g) (ap : AperiodicOn g (frontier D)) :
    Ellipsoid D := by
  obtain ⟨Q, L, eq⟩ := s.equation h ap
  apply ellipsoidOfConicSections h
  · exact Complex.finrank_real_complex.ge
  · exact fun _ _ => ⟨Q, L, fun z _ => eq z⟩

end Auerbach
