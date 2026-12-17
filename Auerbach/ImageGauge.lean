import Auerbach.Planes
import Mathlib.Topology.Maps.Proper.Basic

/-! Continuity of the gauge of a moving linear image. -/
noncomputable section
open Set Function Filter Topology
namespace Auerbach
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set E}
  {X : Type*} [TopologicalSpace X] {P : X → E →L[ℝ] ℂ}

theorem Body.shadow (h : Body K) {p : E →L[ℝ] ℂ} (hp : Surjective p) : Body (p '' K) := by
  let _ := FiniteDimensional.complete ℝ E
  refine ⟨h.compact.image p.continuous, h.convex.linear_image p.toLinearMap, ?_⟩
  simpa only [map_zero] using (p.isOpenMap hp).image_mem_nhds h.origin

omit [FiniteDimensional ℝ E] in
private theorem shadowBound (h : Body K) (p : E →L[ℝ] ℂ) (v : E) :
    gauge (p '' K) (p v) ≤ gauge K v := by
  have hsub : K ⊆ p ⁻¹' (p '' K) := subset_preimage_image _ _
  have b := gauge_mono (absorbent_nhds_zero h.origin) hsub v
  simpa only [gauge_def', mem_preimage, map_smul] using b

private theorem shadowSublevel (h : Body K) {p : E →L[ℝ] ℂ} (hp : Surjective p)
    {r : ℝ} (hr : 0 < r) (z : ℂ) :
    gauge (p '' K) z ≤ r ↔ ∃ v : K, z = r • p v := by
  constructor
  · intro hz
    have m : r⁻¹ • z ∈ p '' K := by
      rw [(h.shadow hp).mem_iff, gauge_smul_of_nonneg (inv_pos.mpr hr).le, smul_eq_mul,
        inv_mul_le_iff₀ hr, mul_one]
      exact hz
    obtain ⟨v, hv, eq⟩ := m
    exact ⟨⟨v,hv⟩, by rw [eq, smul_inv_smul₀ hr.ne']⟩
  · rintro ⟨v, rfl⟩
    rw [gauge_smul_of_nonneg hr.le, smul_eq_mul]
    exact mul_le_of_le_one_right hr.le (gauge_le_one_of_mem (mem_image_of_mem _ v.property))

omit [FiniteDimensional ℝ E] in
private theorem liftNearby (c : Continuous P) (s : ∀ x, Surjective (P x))
    (q : X × ℂ) (w : E) (hw : P q.1 w = q.2) :
    ∃ f : X × ℂ → E, ContinuousAt f q ∧ f q = w ∧ ∀ᶠ y in 𝓝 q, P y.1 (f y) = y.2 := by
  obtain ⟨B, hb⟩ := rightSection (s q.1)
  let A := fun y : X × ℂ => (P y.1).comp B
  have a : Continuous A := (c.comp continuous_fst).clm_comp continuous_const
  have aq : A q = 1 := hb
  have inv : ContinuousAt (fun y => Ring.inverse (A y)) q := by
    refine ContinuousAt.comp (f := A) (g := Ring.inverse) ?_ a.continuousAt
    rw [aq]
    exact NormedRing.inverse_continuousAt 1
  refine ⟨fun y => w + B (Ring.inverse (A y) (y.2 - P y.1 w)), ?_, ?_, ?_⟩
  · exact continuousAt_const.add (B.continuous.continuousAt.comp
      (inv.clm_apply (continuousAt_snd.sub
        ((c.comp continuous_fst).continuousAt.clm_apply continuousAt_const))))
  · simp [hw]
  · have u : ∀ᶠ y in 𝓝 q, IsUnit (A y) :=
      a.continuousAt.eventually (Units.isOpen.mem_nhds (by change IsUnit (A q); rw [aq]; exact isUnit_one))
    filter_upwards [u] with y hy
    rw [map_add]
    change P y.1 w + (A y * Ring.inverse (A y)) (y.2 - P y.1 w) = y.2
    rw [Ring.mul_inverse_cancel _ hy]
    exact add_sub_cancel _ _

theorem continuousShadowGauge (h : Body K) (c : Continuous P) (s : ∀ x, Surjective (P x)) :
    Continuous fun q : X × ℂ => gauge (P q.1 '' K) q.2 := by
  let g := fun q : X × ℂ => gauge (P q.1 '' K) q.2
  refine continuous_iff_continuousAt.mpr fun q => tendsto_order.mpr ⟨?_, ?_⟩
  · intro r hr
    by_cases hr' : r < 0
    · exact Eventually.of_forall fun y => hr'.trans_le (gauge_nonneg _)
    obtain ⟨a, ha, hb⟩ := exists_between hr
    have pos := lt_of_le_of_lt (le_of_not_gt hr') ha
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp h.compact
    have cl : IsClosed {y | g y ≤ a} := by
      let S := {p : (X × ℂ) × K | p.1.2 = a • P p.1.1 p.2}
      have hs : IsClosed S := by
        refine isClosed_eq (f := fun p : (X × ℂ) × K => p.1.2)
          (g := fun p => a • P p.1.1 p.2) (by fun_prop) ?_
        have b : Continuous fun p : (X × ℂ) × K => P p.1.1 := c.comp continuous_fst.fst
        exact (continuous_const (y := a)).smul (b.clm_apply (continuous_subtype_val.comp continuous_snd))
      have eq : {y | g y ≤ a} = Prod.fst '' S := by
        ext y
        rw [mem_ofPred_eq, shadowSublevel h (s y.1) pos]
        exact ⟨fun ⟨v,e⟩ => ⟨(y,v),e,rfl⟩, by rintro ⟨⟨_,v⟩,e,rfl⟩; exact ⟨v,e⟩⟩
      rw [eq]
      exact isClosedMap_fst_of_compactSpace _ hs
    filter_upwards [cl.isOpen_compl.mem_nhds (show q ∈ {y | g y ≤ a}ᶜ from not_le.mpr hb)]
      with y hy
    exact ha.trans (lt_of_not_ge hy)
  · intro r hr
    obtain ⟨a, ha, hb⟩ := exists_between hr
    have pos := lt_of_le_of_lt (gauge_nonneg _) ha
    obtain ⟨v, hv⟩ := (shadowSublevel h (s q.1) pos q.2).mp ha.le
    obtain ⟨f, cf, eq, near⟩ := liftNearby c s q (a • (v : E)) (by rw [map_smul, ← hv])
    have lt : gauge K (f q) < r := by
      rw [eq, gauge_smul_of_nonneg pos.le, smul_eq_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right pos.le (gauge_le_one_of_mem v.property)) hb
    have ct := (continuous_gauge h.convex h.origin).continuousAt.comp cf
    filter_upwards [near, ct.eventually (gt_mem_nhds lt)] with y hy hlt
    exact lt_of_le_of_lt (by rw [← hy]; exact shadowBound h _ _) hlt

end Auerbach
