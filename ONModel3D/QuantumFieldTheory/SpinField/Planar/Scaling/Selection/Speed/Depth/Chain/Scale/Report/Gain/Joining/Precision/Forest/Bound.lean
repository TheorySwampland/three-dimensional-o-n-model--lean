module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Residue
import Mathlib.Tactic.Positivity

/-! Test a branch against an arbitrary exterior factor. A residual
may be left on the same sample. This permits multiplication across
arbitrarily many siblings with no loss in the exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

variable {α Ω : Type*} [MeasurableSpace Ω]

def value (μ : Measure Ω) (X : Ω → ℝ) : ℝ := ∫ ω, X ω ∂μ

def Allow (L : Layout α Ω) (μ : Measure Ω) (U : Set α) (H : Ω → ℝ) (a : ℝ) : Prop :=
  ∀ {Z}, Residue L U Z → value μ (H*Z) ≤ a

structure Bound (L : Layout α Ω) (μ : Measure Ω) (U : Set α) (X : Ω → ℝ) (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  test : L.test U X
  apply : ∀ {V H a}, Disjoint U V → L.test V H → 0 ≤ a → Allow L μ U H a →
    value μ (H*X) ≤ c*a

variable {L : Layout α Ω} {μ : Measure Ω} {U V W : Set α}
    {H X Y : Ω → ℝ} {a c d : ℝ}

theorem Allow.empty (h : Allow L μ U H a) : value μ H ≤ a := by
  simpa only [mul_one] using h (Pack.unit U)

theorem Allow.restrict (h : Allow L μ U H a) (hV : V ⊆ U) : Allow L μ V H a :=
  fun {_} hz => h (.enlarge hV hz)

theorem Allow.keep (h : Allow L μ (U ∪ V) H a) (hd : Disjoint U V)
    (hx : Residue L U X) : Allow L μ V (H*X) a := by
  intro Z hz
  rw [mul_assoc]
  exact h (.join hd hx hz)

theorem Bound.residue (h : Residue L U X) : Bound L μ U X 1 :=
  ⟨zero_le_one,Residue.test h,fun {_ _ _} _ _ _ ha => by rw [one_mul]; exact ha h⟩

theorem Bound.enlarge (h : Bound L μ U X c) (hU : U ⊆ V) : Bound L μ V X c :=
  ⟨h.nonneg,L.enlarge hU h.test,fun {_ _ _} hd ht ha hb =>
    h.apply (hd.mono_left hU) ht ha (Allow.restrict hb hU)⟩

theorem Bound.mono (h : Bound L μ U X c) (hc : c ≤ d) : Bound L μ U X d :=
  ⟨h.nonneg.trans hc,h.test,fun {_ _ _} hd ht ha hb =>
    (h.apply hd ht ha hb).trans (mul_le_mul_of_nonneg_right hc ha)⟩

theorem Bound.mul (h : Bound L μ U X c) (k : Bound L μ V Y d) (hd : Disjoint U V) :
    Bound L μ (U ∪ V) (X*Y) (c*d) := by
  refine ⟨mul_nonneg h.nonneg k.nonneg,L.join hd h.test k.test,?_⟩
  intro W H a hw ht ha hb
  obtain ⟨hu,hv⟩ := disjoint_union_left.mp hw
  rw [mul_comm X Y,← mul_assoc,mul_assoc c]
  refine h.apply (disjoint_union_right.mpr ⟨hu,hd⟩) (L.join hv.symm ht k.test)
    (mul_nonneg k.nonneg ha) ?_
  intro Z hz
  rw [mul_right_comm]
  exact k.apply (disjoint_union_right.mpr ⟨hv,hd.symm⟩)
    (L.join hu.symm ht (Residue.test hz)) ha (Allow.keep hb hd hz)

theorem Bound.integral (h : Bound L μ U X c) (hl : Second μ L.leg) (hg : Second μ L.gap) :
    value μ X ≤ c := by
  have he : Allow L μ U 1 1 := by
    intro Z hz
    rw [one_mul]
    exact Residue.bound hz hl hg
  simpa only [one_mul,mul_one] using h.apply (Set.disjoint_empty U) (L.unit ∅) zero_le_one he

theorem Bound.prod {ι : Type*} {s : Finset ι} {A : ι → Set α}
    {f : ι → Ω → ℝ} {w : ι → ℝ}
    (h : ∀ i ∈ s, Bound L μ (A i) (f i) (w i)) (hd : (s : Set ι).PairwiseDisjoint A) :
    Bound L μ (⋃ i ∈ s, A i) (∏ i ∈ s, f i) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty,Finset.prod_empty]
    exact Bound.residue (Pack.unit _)
  | insert i s hi ih =>
    have hx : Disjoint (A i) (⋃ j ∈ s, A j) := by
      refine disjoint_iUnion_right.mpr fun j => disjoint_iUnion_right.mpr fun hj => ?_
      exact hd (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj) (by
        rintro rfl
        exact hi hj)
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.set_biUnion_insert]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
        (hd.subset (Finset.coe_subset.mpr (Finset.subset_insert i s)))) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
