module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Order.Fixed

/-! A low-order word costs at most one sum of Newton kernels when a single
magnetic label moves. All constants are independent of its position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R : ℕ} {p q : Fin n → Space} {k : Fin n} {s D : Finset (Fin n)}
  {f : Fin n → Fin N → ℝ} {a : Fin 3} {C : ℝ}

def sourceSum (q : Fin n → Space) (k : Fin n) := ∑ l, ‖q k - q l‖⁻¹

theorem sourceSum_pos (hn : 2 ≤ n) (hq : ∀ l m, l ≠ m → q l a ≠ q m a)
    (k : Fin n) : 0 < sourceSum q k := by
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨l,hl⟩ := exists_ne k
  have h : q k ≠ q l := fun e => hq k l hl.symm (by rw [e])
  exact Finset.sum_pos' (fun _ _ => inv_nonneg.mpr (norm_nonneg _))
    ⟨l,Finset.mem_univ _,inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr h))⟩

theorem edge_total (hf : ∀ l, ∑ c ∈ Finset.univ.erase i, f l c ^ 2 ≤ 1) (hC : 0 ≤ C)
    {A : Fin n → ℝ} (h : ∀ l ∈ s, A l ≤ C) :
    (∑ l ∈ s, skew i (f k) (f l) * ‖q k - q l‖⁻¹ * A l) ≤ 2 * C * sourceSum q k := by
  rw [sourceSum,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := s) (g := fun l => 2 * C * ‖q k - q l‖⁻¹) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
  intro l hl
  have hs := skew_bounds (hf k) (hf l)
  have hn : 0 ≤ ‖q k - q l‖⁻¹ := by positivity
  refine (mul_le_mul_of_nonneg_left (h _ hl) (mul_nonneg hs.1 hn)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.2 hC) hn

theorem pull_bound (hf : Admissible i f D) (hD : D ⊆ s) (hk : k ∈ s \ D)
    (hC : 0 < C) (h : ∀ (S T : Finset (Fin n)), k ∉ S → Admissible i f T → T ⊆ S →
      atPoints i j ν R f q S T ≤ C)
    {B : ℝ} (hα : 0 ≤ coefficient i j ν R ∧ coefficient i j ν R ≤ B) :
    Circle.pulled i j ν R f q (corners R q) s D k ≤ (2 * C + B * (2 * C)) * sourceSum q k := by
  have hkD := (Finset.mem_sdiff.mp hk).2
  rw [Circle.pulled,add_mul,mul_assoc B]
  refine add_le_add (edge_total hf.1 hC.le (fun l hl => ?_))
    (mul_le_mul_of_nonneg_left (edge_total hf.1 hC.le (fun l hl => ?_)) hα.1 |>.trans
      (mul_le_mul_of_nonneg_right hα.2 (mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)))))
  · have hlD := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hl)).2
    refine h _ D (fun e => Finset.notMem_erase k s (Finset.mem_of_mem_erase e)) hf (fun m hm => ?_)
    exact Finset.mem_erase.mpr ⟨fun e => hlD (e ▸ hm),Finset.mem_erase.mpr
      ⟨fun e => hkD (e ▸ hm),hD hm⟩⟩
  · refine h _ _ (Finset.notMem_erase k s) ⟨hf.1,fun m hm => hf.2 m (Finset.mem_of_mem_erase hm)⟩
      (fun m hm => ?_)
    have hm' := Finset.mem_of_mem_erase hm
    exact Finset.mem_erase.mpr ⟨fun e => hkD (e ▸ hm'),hD hm'⟩

theorem Context.low_bound (H : Context i j β ν) (hn : 2 ≤ n) (hp : Function.Injective p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : Fin n) (q : Fin n → Space) (a : Fin 3),
      Fixed k p q → (∀ l m, l ≠ m → q l a ≠ q m a) → ∀ (f : Fin n → Fin N → ℝ),
      ∀ᶠ R in atTop, ∀ (s D : Finset (Fin n)), Admissible i f D → D ⊆ s → D.card ≤ 2 →
        k ∈ s \ D → atPoints i j ν R f q s D ≤ C * sourceSum q k := by
  obtain ⟨C,hC,h1⟩ := H.tail_bound hp
  obtain ⟨A,B,hA,h2⟩ := H.free.positive H.state H.ne
  have hB : 0 < B := by
    obtain ⟨R,h3,h4⟩ := h2.exists
    linarith
  refine ⟨1 + (2 * C + B * (2 * C)),by positivity,fun k q a hv hq f => ?_⟩
  have h3 := sourceSum_pos hn hq k
  refine eventually_all.mpr fun s => eventually_all.mpr fun D => ?_
  by_cases ht : Admissible i f D ∧ D ⊆ s ∧ D.card ≤ 2 ∧ k ∈ s \ D
  · obtain ⟨hf,hD,hb,hk⟩ := ht
    filter_upwards [h1,h2,(H.pull_low hf hq hD hb hk).eventually_le_const h3]
      with R h4 h5 h6 _ _ _ _
    have h7 := pull_bound (i := i) (j := j) (ν := ν) (R := R) (q := q)
      hf hD hk hC (fun S T hS hf' hT => by
        rw [hv.word hS hT]
        exact h4 f S T hf' hT) ⟨hA.le.trans h5.1,h5.2⟩
    rw [add_mul,one_mul]
    exact (sub_le_iff_le_add.mp h6).trans (add_le_add le_rfl h7)
  · exact .of_forall fun _ hf hD hb hk => (ht ⟨hf,hD,hb,hk⟩).elim


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
