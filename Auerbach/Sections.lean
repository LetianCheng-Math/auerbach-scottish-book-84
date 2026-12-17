import Mathlib.Analysis.Convex.Gauge
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Gluing conic equations from two-dimensional sections.
Only the forward implication on the boundary is required. -/

noncomputable section
open Set Module QuadraticMap Topology
namespace Auerbach

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Body (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  origin : K ∈ 𝓝 0

variable {K : Set E}

theorem Body.pos (h : Body K) {x : E} (hx : x ≠ 0) : 0 < gauge K x :=
  (gauge_pos (absorbent_nhds_zero h.origin) (h.compact.isVonNBounded ℝ)).2 hx

theorem Body.ray (h : Body K) {x : E} (hx : x ≠ 0) :
    (gauge K x)⁻¹ • x ∈ frontier K := by
  rw [← gauge_eq_one_iff_mem_frontier h.convex h.origin,
    gauge_smul_of_nonneg (inv_nonneg.mpr (h.pos hx).le), smul_eq_mul,
    inv_mul_cancel₀ (h.pos hx).ne']

/-- The equation may depend on the plane and only concerns its section. -/
def ConicOn (K : Set E) (P : Submodule ℝ E) : Prop :=
  ∃ (Q : QuadraticForm ℝ E) (L : E →ₗ[ℝ] ℝ), ∀ x ∈ P, x ∈ frontier K → Q x + L x = 1

private theorem recover (h : Body K) {P : Submodule ℝ E}
    {Q : QuadraticForm ℝ E} {L : E →ₗ[ℝ] ℝ}
    (hc : ∀ x ∈ P, x ∈ frontier K → Q x + L x = 1) (x : E) (hx : x ∈ P) :
    gauge K x * gauge K (-x) = Q x ∧ gauge K x - gauge K (-x) = L x := by
  have rayEq (z : E) (hz : z ∈ P) : Q z + gauge K z * L z = gauge K z ^ 2 := by
    by_cases h0 : z = 0
    · simp [h0]
    have a := hc _ (P.smul_mem _ hz) (h.ray h0)
    rw [Q.map_smul, map_smul, smul_eq_mul, smul_eq_mul] at a
    have hp := (h.pos h0).ne'
    field_simp at a
    linear_combination a
  by_cases h0 : x = 0
  · simp [h0]
  have a := rayEq x hx
  have b := rayEq (-x) (P.neg_mem hx)
  rw [Q.map_neg, map_neg] at b
  have hn := (add_pos (h.pos h0) (h.pos (neg_ne_zero.mpr h0))).ne'
  have l : gauge K x - gauge K (-x) = L x := by
    apply mul_left_cancel₀ hn
    linear_combination b - a
  rw [← l] at a
  exact ⟨by linear_combination -a, l⟩

/-- A two-vector test suffices for the three-vector polarization identity. -/
theorem glue {q l : E → ℝ}
    (h : ∀ x y : E, ∃ (P : Submodule ℝ E) (Q : QuadraticForm ℝ E) (L : E →ₗ[ℝ] ℝ),
      x ∈ P ∧ y ∈ P ∧ ∀ z ∈ P, q z = Q z ∧ l z = L z) :
    ∃ (Q : QuadraticForm ℝ E) (L : E →ₗ[ℝ] ℝ), (∀ x, q x = Q x) ∧ (∀ x, l x = L x) := by
  have hl : ∀ x y, l (x + y) = l x + l y := by
    intro x y
    obtain ⟨P, Q, L, hx, hy, e⟩ := h x y
    rw [(e _ (P.add_mem hx hy)).2, (e x hx).2, (e y hy).2, map_add]
  have sl (a : ℝ) (x : E) : l (a • x) = a • l x := by
    obtain ⟨P, Q, L, hx, _, e⟩ := h x x
    rw [(e _ (P.smul_mem a hx)).2, (e x hx).2, map_smul]
  have sq (a : ℝ) (x : E) : q (a • x) = (a * a) • q x := by
    obtain ⟨P, Q, L, hx, _, e⟩ := h x x
    rw [(e _ (P.smul_mem a hx)).1, (e x hx).1, Q.map_smul]
  have sp (a : ℝ) (x y : E) : polar q (a • x) y = a • polar q x y := by
    obtain ⟨P, Q, L, hx, hy, e⟩ := h x y
    have pe (z : E) (hz : z ∈ P) : polar q z y = polar Q z y := by
      unfold polar
      rw [(e _ (P.add_mem hz hy)).1, (e z hz).1, (e y hy).1]
    rw [pe _ (P.smul_mem a hx), pe x hx, Q.polar_smul_left]
  have para (x z : E) : q (x + z) + q (x - z) = 2 * q x + 2 * q z := by
    obtain ⟨P, Q, L, hx, hz, e⟩ := h x z
    rw [(e _ (P.add_mem hx hz)).1, (e _ (P.sub_mem hx hz)).1, (e x hx).1,
        (e z hz).1, sub_eq_add_neg, QuadraticMap.map_add Q x z,
        QuadraticMap.map_add Q x (-z), Q.map_neg, Q.polar_neg_right]
    ring
  have mid (x z y : E) :
      polar q (x + z) y + polar q (x - z) y = 2 * polar q x y := by
    unfold polar
    rw [add_right_comm x z y, sub_add_eq_add_sub x z y]
    linear_combination para (x + y) z - para x z
  have add (x z y : E) : polar q (x + z) y = polar q x y + polar q z y := by
    have a := mid z x y
    have b := sp (-1) (x - z) y
    rw [add_comm z x] at a
    rw [neg_one_smul, neg_sub, neg_one_smul] at b
    linarith [mid x z y]
  exact ⟨ofPolar q sq add sp, ⟨⟨l, hl⟩, sl⟩, fun _ => rfl, fun _ => rfl⟩

theorem globalEquation (h : Body K)
    (hc : ∀ x y : E, ∃ P : Submodule ℝ E, x ∈ P ∧ y ∈ P ∧ ConicOn K P) :
    ∃ (Q : QuadraticForm ℝ E) (L : E →ₗ[ℝ] ℝ), (∀ x, x ≠ 0 → 0 < Q x) ∧
      (∀ x, x ∈ K ↔ Q x + L x ≤ 1) ∧ (∀ x, x ∈ frontier K ↔ Q x + L x = 1) := by
  obtain ⟨Q, L, hQ, hL⟩ := glue (q := fun x => gauge K x * gauge K (-x))
      (l := fun x => gauge K x - gauge K (-x)) (by
        intro x y
        obtain ⟨P, hx, hy, q, l, e⟩ := hc x y
        exact ⟨P, q, l, hx, hy, recover h e⟩)
  have fac (x : E) : Q x + L x - 1 = (gauge K x - 1) * (gauge K (-x) + 1) := by
    rw [← hQ, ← hL]
    ring
  have hp (x : E) : 0 < gauge K (-x) + 1 := add_pos_of_nonneg_of_pos (gauge_nonneg _) one_pos
  refine ⟨Q, L, fun x hx => (hQ x) ▸ mul_pos (h.pos hx) (h.pos (neg_ne_zero.mpr hx)), ?_, ?_⟩
  · intro x
    have m := @gauge_le_one_iff_mem_closure E _ _ K x _ _ _ h.convex h.origin
    rw [h.compact.isClosed.closure_eq] at m
    rw [← m, ← sub_nonpos (b := (1 : ℝ)) (a := Q x + L x), fac,
      ← zero_mul (gauge K (-x) + 1), mul_le_mul_iff_left₀ (hp x), sub_nonpos]
  · intro x
    rw [← gauge_eq_one_iff_mem_frontier h.convex h.origin,
      ← sub_eq_zero (a := Q x + L x), fac, mul_eq_zero, or_iff_left (hp x).ne', sub_eq_zero]

end Auerbach
