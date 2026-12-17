import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Piecewise

/-! Gluing local identifications on a square by joining adjacent rectangles. -/
noncomputable section
open Set Function unitInterval
namespace Auerbach

abbrev Chart := Circle ≃ₜ Circle

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def JointOn (s : Set X) (F : X → Chart) : Prop :=
  ContinuousOn (fun p : X × Circle => F p.1 p.2) (s ×ˢ univ) ∧
  ContinuousOn (fun p : X × Circle => (F p.1).symm p.2) (s ×ˢ univ)

namespace JointOn
variable {s t : Set X} {F G : X → Chart}

theorem mono (h : JointOn s F) (sub : t ⊆ s) : JointOn t F :=
  ⟨h.1.mono (prod_mono sub Subset.rfl), h.2.mono (prod_mono sub Subset.rfl)⟩

theorem symm (h : JointOn s F) : JointOn s fun x => (F x).symm := ⟨h.2, h.1⟩

theorem trans (hf : JointOn s F) (hg : JointOn s G) :
    JointOn s fun x => (F x).trans (G x) := by
  constructor
  · exact hg.1.comp (continuous_fst.continuousOn.prodMk hf.1) fun _ h => ⟨h.1, trivial⟩
  · exact hf.2.comp (continuous_fst.continuousOn.prodMk hg.2) fun _ h => ⟨h.1, trivial⟩

theorem comp (hf : JointOn s F) {r : Y → X} (cr : Continuous r)
    {u : Set Y} (hr : MapsTo r u s) : JointOn u (F ∘ r) := by
  have a : Continuous fun p : Y × Circle => (r p.1, p.2) :=
    (cr.comp continuous_fst).prodMk continuous_snd
  have b : MapsTo (fun p : Y × Circle => (r p.1, p.2)) (u ×ˢ univ) (s ×ˢ univ) :=
    fun _ h => ⟨hr h.1, trivial⟩
  exact ⟨hf.1.comp a.continuousOn b, hf.2.comp a.continuousOn b⟩

theorem congr (hf : JointOn s F) (e : EqOn G F s) : JointOn s G := by
  constructor
  · exact hf.1.congr fun p hp => congrArg (fun a : Chart => a p.2) (e hp.1)
  · exact hf.2.congr fun p hp => congrArg (fun a : Chart => a.symm p.2) (e hp.1)

theorem union (hf : JointOn s F) (hg : JointOn t F) (hs : IsClosed s) (ht : IsClosed t) :
    JointOn (s ∪ t) F := by
  unfold JointOn
  rw [union_prod]
  exact ⟨hf.1.union_of_isClosed hg.1 (hs.prod isClosed_univ) (ht.prod isClosed_univ),
    hf.2.union_of_isClosed hg.2 (hs.prod isClosed_univ) (ht.prod isClosed_univ)⟩

end JointOn

/-- Frames at any two parameters differ on the right by model symmetries. -/
def Stable (A : X → Set Chart) : Prop :=
  ∀ x y, ∀ f ∈ A x, ∀ g ∈ A y, ∀ k ∈ A y, (k.trans g.symm).trans f ∈ A x

def SectionOn (A : X → Set Chart) (s : Set X) : Prop :=
  ∃ F : X → Chart, JointOn s F ∧ ∀ x ∈ s, F x ∈ A x

def LocalCharts (A : X → Set Chart) : Prop :=
  ∀ x, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ SectionOn A U

theorem SectionOn.mono {A : X → Set Chart} {s t : Set X} (h : SectionOn A s) (sub : t ⊆ s) :
    SectionOn A t := by
  obtain ⟨F, hf, a⟩ := h
  exact ⟨F, hf.mono sub, fun x hx => a x (sub hx)⟩

theorem joinCharts {A : X → Set Chart} (ha : Stable A) {s t : Set X}
    (hs : IsClosed s) (ht : IsClosed t) (fs : SectionOn A s) (ft : SectionOn A t)
    (r : X → X) (cr : Continuous r) (hr : MapsTo r t (s ∩ t))
    (er : ∀ x ∈ s ∩ t, r x = x) : SectionOn A (s ∪ t) := by
  classical
  obtain ⟨F, hf, af⟩ := fs
  obtain ⟨G, hg, ag⟩ := ft
  let B := fun x => ((F (r x)).trans (G (r x)).symm).trans (G x)
  have hb : JointOn t B :=
    ((hf.comp cr (fun _ h => (hr h).1)).trans
      (hg.comp cr (fun _ h => (hr h).2)).symm).trans hg
  have ab (x : X) (hx : x ∈ t) : B x ∈ A x :=
    ha x (r x) _ (ag _ hx) _ (ag _ (hr hx).2) _ (af _ (hr hx).1)
  let H := s.piecewise F B
  have es : EqOn H F s := fun _ h => piecewise_eq_of_mem _ _ _ h
  have et : EqOn H B t := by
    intro x hx
    by_cases h : x ∈ s
    · rw [es h]
      ext u
      simp [B, er x ⟨h, hx⟩]
    · exact piecewise_eq_of_notMem _ _ _ h
  refine ⟨H, (hf.congr es).union (hb.congr et) hs ht, fun x hx => ?_⟩
  rcases hx with h | h
  · rw [es h]; exact af x h
  · rw [et h]; exact ab x h

theorem squareCharts {A : I × I → Set Chart} (ha : Stable A) (hl : LocalCharts A) :
    SectionOn A univ := by
  choose U op mem sec using hl
  obtain ⟨t, zero, mono, ⟨N, last⟩, cover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self op
      (fun x _ => mem_iUnion.mpr ⟨x, mem x⟩)
  let J := fun n => Icc (t n) (t (n + 1))
  have step (i : ℕ) : t i ≤ t (i+1) := mono (Nat.le_succ i)
  have cell (i j : ℕ) : SectionOn A (J i ×ˢ J j) := by
    obtain ⟨x, sub⟩ := cover i j
    exact (sec x).mono sub
  have row (j : ℕ) : SectionOn A (univ ×ˢ J j) := by
    have across (i : ℕ) : SectionOn A (Icc (t 0) (t (i+1)) ×ˢ J j) := by
      induction i with
      | zero => exact cell 0 j
      | succ i ih =>
        have le := mono (Nat.zero_le (i+1))
        rw [← Icc_union_Icc_eq_Icc le (step (i+1)), union_prod]
        refine joinCharts ha (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
          ih (cell (i+1) j) (fun x => (t (i+1), x.2)) (continuous_const.prodMk continuous_snd)
          (fun _ h => ⟨⟨⟨le, le_rfl⟩, h.2⟩, ⟨⟨le_rfl, step _⟩, h.2⟩⟩) ?_
        exact fun x h => Prod.ext (le_antisymm h.2.1.1 h.1.1.2) rfl
    simpa only [zero, last _ (Nat.le_succ N), ← unitInterval.univ_eq_Icc] using across N
  have up (j : ℕ) : SectionOn A (univ ×ˢ Icc (t 0) (t (j+1))) := by
    induction j with
    | zero => exact row 0
    | succ j ih =>
      have le := mono (Nat.zero_le (j+1))
      rw [← Icc_union_Icc_eq_Icc le (step (j+1)), prod_union]
      refine joinCharts ha (isClosed_univ.prod isClosed_Icc) (isClosed_univ.prod isClosed_Icc)
        ih (row (j+1)) (fun x => (x.1, t (j+1))) (continuous_fst.prodMk continuous_const)
        (fun _ h => ⟨⟨h.1, le, le_rfl⟩, ⟨h.1, le_rfl, step _⟩⟩) ?_
      exact fun x h => Prod.ext rfl (le_antisymm h.2.2.1 h.1.2.2)
  simpa only [zero, last _ (Nat.le_succ N), ← unitInterval.univ_eq_Icc, univ_prod_univ] using up N

end Auerbach
