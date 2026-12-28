module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Diagonal.Definition
public import Mathlib.Order.Filter.AtTopBot.Interval
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! # Fejér summation of a transverse correlation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal

open MeasureTheory Filter
open scoped Topology ComplexConjugate

open Finset

private theorem border {E : Type*} [AddCommMonoid E] (f : ℤ → E) (n : ℕ) :
    (∑ i ∈ range n, f ((n:ℤ)-i)) + (∑ j ∈ range (n+1), f ((j:ℤ)-n)) =
      ∑ k ∈ Icc (-(n:ℤ)) n, f k := by
  have hs : Icc (-(n:ℤ)) n = Icc 1 (n:ℤ) ∪ Icc (-(n:ℤ)) 0 := by
    ext k
    simp only [mem_Icc,mem_union]
    omega
  have hd : Disjoint (Icc 1 (n:ℤ)) (Icc (-(n:ℤ)) 0) := by
    rw [disjoint_left]
    intro k ha hb
    simp only [mem_Icc] at ha hb
    omega
  rw [hs,sum_union hd]
  congr 1
  · refine sum_bij' (fun i _ => (n:ℤ)-i) (fun j _ => ((n:ℤ)-j).toNat)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intros; simp only [mem_range,mem_Icc] at *; omega
  · refine sum_bij' (fun i _ => (i:ℤ)-n) (fun j _ => (j+n).toNat)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    all_goals intros; simp only [mem_range,mem_Icc] at *; omega

theorem rectangle {E : Type*} [AddCommMonoid E] (f : ℤ → E) (n : ℕ) :
    (∑ i ∈ range n, ∑ j ∈ range n, f ((j:ℤ)-i)) =
      ∑ k ∈ range n, ∑ u ∈ Icc (-(k:ℤ)) k, f u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ (n := n) (f := fun k =>
      ∑ u ∈ Icc (-(k:ℤ)) k, f u)]
    conv_lhs =>
      lhs
      arg 2
      ext i
      rw [sum_range_succ]
    rw [sum_add_distrib, ih, add_assoc, border]

def average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℤ → E)
    (n : ℕ) : E := (n:ℝ)⁻¹ • ∑ i ∈ range n, ∑ j ∈ range n, f ((j:ℤ)-i)

theorem tendsto_average {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℤ → E} (h : Summable f) : Tendsto (average f) atTop (𝓝 (∑' i, f i)) := by
  have hh : Tendsto (fun n : ℕ => ∑ k ∈ Icc (-(n:ℤ)) n, f k) atTop (𝓝 (∑' i, f i)) :=
    h.hasSum.comp Finset.tendsto_Icc_neg
  unfold average
  simp only [rectangle]
  exact hh.cesaro_smul

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Diagonal
end
