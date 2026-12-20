module

public import ONModel3D.StatisticalMechanics.Lateral.Probe
public import ONModel3D.StatisticalMechanics.Lateral.Move
public import ONModel3D.StatisticalMechanics.Lateral.Levels
public import ONModel3D.StatisticalMechanics.Lateral.Operator
public import ONModel3D.StatisticalMechanics.Lateral.Iteration
public import ONModel3D.StatisticalMechanics.Lateral.Column

/-! Group a finite set of translated probes by their bond height. The
insertion on an edge can depend on the height and on every block in
the section. See ising-ii/lateral.md, lines 18–28, and os/vector/surface.md,
lines 73–88. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def factors (I : Finset Site) (F : C(SpinConfiguration N,ℝ)) (t : Site → ℝ) :
    C(SpinConfiguration N,ℝ) :=
  ∏ x ∈ I, (1 + t x • F.comp ⟨shift x, continuous_shift _⟩)

theorem factors_apply (I : Finset Site) (F : C(SpinConfiguration N,ℝ)) (t : Site → ℝ)
    (σ : SpinConfiguration N) :
    factors I F t σ = ∏ x ∈ I, (1 + t x * F (shift x σ)) := by
  simp only [factors,ContinuousMap.prod_apply,ContinuousMap.add_apply,ContinuousMap.one_apply,
    ContinuousMap.smul_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk,smul_eq_mul]

variable {I : Finset Site}

def blocks (h : ∀ x ∈ I, move (foot k x) S ⊆ B) (a d : C(Pattern N S,ℝ))
    (t : Site → ℝ) (x : Site) : Block N B :=
  if hx : x ∈ I then moved (foot k x) (h x hx) a d (t x) else ⟨∅,Finset.empty_subset B,0,0,0⟩

def array (k : Fin 3) (I : Finset Site) (u : Site → Block N B) (β : ℝ) (s : ℤ) :
    C(Pattern N B × Pattern N B,ℝ) := ∏ x ∈ atLevel k I s, (u x).weight β

def charge (k : Fin 3) (I : Finset Site) (u : Site → Block N B) (β : ℝ) (s : ℤ) : ℝ :=
  ∑ x ∈ atLevel k I s, (u x).cost β

variable (h : ∀ x ∈ I, move (foot k x) S ⊆ B) (a d : C(Pattern N S,ℝ)) (t : Site → ℝ)

theorem array_step (hβ : 0 ≤ β)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x S) (move y S)) (s : ℤ) :
    BoundedStep (spin N B hβ) (array k I (blocks h a d t) β s)
      (charge k I (blocks h a d t) β s) := by
  refine packed_step hβ _ _ ?_
  intro x hx y hy he
  obtain ⟨hx,hxs⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,hys⟩ := Finset.mem_filter.mp hy
  simp only [blocks,dite_eq_left hx,dite_eq_left hy,moved_S]
  exact disjoint_foot k S (hxs.trans hys.symm) (hd x hx y hy he)

theorem array_charge (β : ℝ) (s : ℤ) (n : ℕ) (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) :
    (∑ l ∈ Finset.range n, charge k I (blocks h a d t) β (s+l)) =
      penalty β a d * ∑ x ∈ I, t x ^ 2 := by
  rw [show (∑ l ∈ Finset.range n, charge k I (blocks h a d t) β (s+l)) =
    ∑ x ∈ I, (blocks h a d t x).cost β from sum_levels k I s n hi _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [blocks,dite_eq_left hx,moved_cost]

theorem array_product (β : ℝ) (s : ℤ) (n : ℕ) (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n) :
    product k B (array k I (blocks h a d t) β) s n = factors I (probe β k a d) t := by
  ext σ
  rw [product_apply,factors_apply,← prod_levels k I s n hi]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [array,ContinuousMap.prod_apply]
  refine Finset.prod_congr rfl fun x hx => ?_
  obtain ⟨hx,hxs⟩ := Finset.mem_filter.mp hx
  rw [blocks,dite_eq_left hx,moved_weight,← hxs,foot_add]
  rfl

include h in
theorem factors_column_le (hβ : 0 ≤ β) (hB : ∀ x ∈ B, x k = 0)
    (hd : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (move x S) (move y S))
    (s : ℤ) (n : ℕ) (hi : ∀ x ∈ I, s ≤ x k ∧ x k < s + n)
    (i j : ℕ) (τ : SpinConfiguration N) :
    (∫ σ, factors I (probe β k a d) t σ
      ∂(volumeLaw β (column k B (s-i) (i+n+j)) 0 τ).toMeasure) ≤
      buffer (spin N B hβ) i j n * Real.exp (penalty β a d * ∑ x ∈ I, t x ^ 2) := by
  rw [← array_product h a d t β s n hi, column_integral hβ hB,← array_charge h a d t β s n hi]
  exact state_run_le _ _ _ _ _ (fun l _ => array_step h a d t hβ hd (s+l)) _ _

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
