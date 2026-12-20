module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.PolynomialDegree
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Oblique

/-! The two inclined axes U and V of longitudinal-zero/short.md, lines 30–48.
All coordinates below are scalar functions on the original sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

variable {N : ℕ+} {x y z : Fin N} {c d : ℝ}

def axisValue (x : Fin N) (s : Spin N) := s.val x

def observedAxis (x y : Fin N) (c d : ℝ) (s : Spin N) :=
  c * s.val x + d * s.val y

def otherAxis (x y : Fin N) (c d : ℝ) (s : Spin N) :=
  d * s.val x - c * s.val y

def axisMean (ν : ProbabilityMeasure (SpinConfiguration N)) (F : Spin N → ℝ) :=
  ∫ σ, F (σ 0) ∂ν.toMeasure

theorem degree_axisValue (x : Fin N) : DegreeLE 1 (axisValue x) := DegreeLE.coordinate x

theorem degree_observedAxis (x y : Fin N) (c d : ℝ) : DegreeLE 1 (observedAxis x y c d) :=
  ((degree_axisValue x).smul c).add ((degree_axisValue y).smul d)

theorem degree_otherAxis (x y : Fin N) (c d : ℝ) : DegreeLE 1 (otherAxis x y c d) :=
  ((degree_axisValue x).smul d).sub ((degree_axisValue y).smul c)

theorem abs_axisValue_le (x : Fin N) (s : Spin N) : |axisValue x s| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le s.val x).trans_eq (norm_eq_of_mem_sphere s)

theorem observedAxis_mem (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (s : Spin N) :
    observedAxis x y c d s ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [observedAxis,← oblique_first hxy hcd]
  exact abs_le.mp (abs_axisValue_le x (rotateSpin (oblique hxy hcd) s))

theorem abs_otherAxis_le (hxy : x ≠ y) (hcd : c^2 + d^2 = 1) (s : Spin N) :
    |otherAxis x y c d s| ≤ 1 := by
  rw [otherAxis,← oblique_second hxy hcd]
  exact abs_axisValue_le y (rotateSpin (oblique hxy hcd) s)

theorem exists_unused_axis (hN : 4 ≤ N.val) (x y z : Fin N) :
    ∃ i : Fin N, i ≠ x ∧ i ≠ y ∧ i ≠ z := by
  have hc : ({x,y,z} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three hN
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  exact ⟨i,by simpa using hi⟩

theorem exists_two_unused_axes (hN : 5 ≤ N.val) (x y z : Fin N) :
    ∃ i j : Fin N, i ≠ j ∧ (x ≠ i ∧ x ≠ j) ∧ (y ≠ i ∧ y ≠ j) ∧ (z ≠ i ∧ z ≠ j) := by
  obtain ⟨i,hx,hy,hz⟩ := exists_unused_axis (by omega) x y z
  have hc : ({i,x,y,z} : Finset (Fin N)).card < (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_insert_le _ _)
      (lt_of_le_of_lt (Nat.succ_le_succ Finset.card_le_three) hN)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
  exact ⟨i,j,Ne.symm hj.1,⟨hx.symm,Ne.symm hj.2.1⟩,
    ⟨hy.symm,Ne.symm hj.2.2.1⟩,hz.symm,Ne.symm hj.2.2.2⟩

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
