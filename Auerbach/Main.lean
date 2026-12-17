import Auerbach.Equator

/-! Projective pullback and the reduction of the section problem to hemispherical data. -/
noncomputable section
open Set Function Module QuadraticMap Topology
namespace Auerbach

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set ℂ} {K : Set E}

/-- Boundary data of a projectivity from the section through o to the model disc.
In coordinates based at o the denominator is normalized to 1 there. Extending the
linear maps off P is harmless. No requirement that the projectivity fix o is made. -/
def SectionToModel (K : Set E) (o : E) (P : Submodule ℝ E) (D : Set ℂ) : Prop :=
  ∃ (M : E →ₗ[ℝ] ℂ) (b : ℂ) (l : E →ₗ[ℝ] ℝ), b ∈ interior D ∧
    ∀ x ∈ P, o + x ∈ frontier K →
      1 + l x ≠ 0 ∧ (1 + l x)⁻¹ • (M x + b) ∈ frontier D

theorem pullback {o : E} {P : Submodule ℝ E} (chart : SectionToModel K o P D)
    (Q : QuadraticForm ℝ ℂ) (L : ℂ →ₗ[ℝ] ℝ)
    (e : ∀ y, y ∈ frontier D ↔ Q y + L y = 1) :
    ConicOn ((fun x => o + x) ⁻¹' K) P := by
  obtain ⟨M, b, l, hb, hm⟩ := chart
  let d := 1 - (Q b + L b)
  have hd : d ≠ 0 := sub_ne_zero.mpr (fun h => ((e b).2 h.symm).2 hb)
  let R := Q.comp M + linMulLin l (L.comp M) - linMulLin l l
  let m := (Q.polarBilin b).comp M + L.comp M + (L b - 2) • l
  refine ⟨d⁻¹ • R, d⁻¹ • m, fun x hx hy => ?_⟩
  change x ∈ frontier ((Homeomorph.addLeft o) ⁻¹' K) at hy
  rw [← Homeomorph.preimage_frontier] at hy
  obtain ⟨nz, im⟩ := hm x hx hy
  have eq := (e _).mp im
  rw [Q.map_smul, map_smul, smul_eq_mul, smul_eq_mul, add_comm (M x) b,
    QuadraticMap.map_add Q, map_add] at eq
  field_simp at eq
  change d⁻¹ * (Q (M x) + l x * L (M x) - l x * l x) +
    d⁻¹ * (polar Q b (M x) + L (M x) + (L b - 2) * l x) = 1
  rw [← mul_add, inv_mul_eq_div, div_eq_iff hd, one_mul]
  unfold d
  linear_combination eq

private theorem unshift (o : E) (S : Set E) : (AffineEquiv.constVAdd ℝ E o) ''
    ((fun x => o + x) ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨-o + x, show o + (-o + x) ∈ S by simpa, show o + (-o + x) = x by simp⟩

/-- A single model with hemispherical frame data suffices in every ambient dimension.
The existence of `frames` is an explicit extra hypothesis in this reduction. -/
theorem ellipsoidOfFrames [FiniteDimensional ℝ E]
    (dim : 2 ≤ finrank ℝ E) (compact : IsCompact K) (convex : Convex ℝ K)
    (o : E) (inside : o ∈ interior K) (frames : Frames D)
    (charts : ∀ P : Submodule ℝ E, finrank ℝ P = 2 → SectionToModel K o P D) :
    Ellipsoid K := by
  let A := Homeomorph.addLeft o
  have h : Body (A ⁻¹' K) := by
    refine ⟨A.isCompact_preimage.mpr compact, convex.translate_preimage_right _, ?_⟩
    rw [← mem_interior_iff_mem_nhds, ← A.preimage_interior]
    change o + 0 ∈ interior K
    rwa [add_zero]
  obtain ⟨q, l, eq⟩ := frames.equation
  obtain ⟨Q, L, _, _, e⟩ := globalEquation frames.transition.body
    (fun _ _ => ⟨⊤, Submodule.mem_top, Submodule.mem_top, q, l, fun z _ => eq z⟩)
  obtain ⟨f, ball, sphere⟩ := ellipsoidOfConicSections h dim
    (fun P d => pullback (charts P d) Q L e)
  refine ⟨f.trans (AffineEquiv.constVAdd ℝ E o), ?_, ?_⟩
  · rw [AffineEquiv.coe_trans, image_comp, ← ball]
    exact (unshift o K).symm
  · rw [AffineEquiv.coe_trans, image_comp, ← sphere, ← A.preimage_frontier]
    exact (unshift o (frontier K)).symm

end Auerbach
