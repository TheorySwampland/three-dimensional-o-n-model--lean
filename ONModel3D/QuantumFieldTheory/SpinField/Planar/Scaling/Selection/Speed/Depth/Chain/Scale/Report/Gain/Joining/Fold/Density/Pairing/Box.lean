module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Box.Expectation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut two disjoint microscopic boxes in the same physical field. The constant is independent of the two radii and the ambient observation space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing

open Critical NonGaussian MeasureTheory Finset Stress.Fixed
open Stress.Fixed.Construction
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

def TwoBox (ν : ProbabilityMeasure (SpinConfiguration 2)) (C : ℝ) : Prop :=
  ∀ {m n : ℕ} {p q : Site}, 1 ≤ m → 1 ≤ n →
    Disjoint (StatisticalMechanics.move p (box (4*m))) (StatisticalMechanics.move q (box (4*n))) →
    ∀ X Y : SpinConfiguration 2 → ℝ, IsBoundedObservable X → IsBoundedObservable Y →
      DependsOn X (box m : Set Site) → DependsOn Y (box n : Set Site) →
      |∫ σ, X (StatisticalMechanics.shift p σ) * Y (StatisticalMechanics.shift q σ) ∂ν.toMeasure| ≤
        C * (prediction X m * prediction Y n)

theorem two_box (hν : IsFreeBoundaryState betaChi ν) : ∃ C ≥ (1:ℝ), TwoBox ν C := by
  obtain ⟨C,hC,h⟩ := Network.Box.expectation_product
  refine ⟨C^2,one_le_pow₀ hC,?_⟩
  intro m n p q hm hn hd X Y hx hy hX hY
  let o (i : Bool) := if i then q else p
  let d (i : Bool) := if i then n else m
  let f (i : Bool) := if i then Y else X
  have hr (i : Bool) : 1 ≤ d i := by
    cases i
    · exact hm
    exact hn
  have hb (i : Bool) : IsBoundedObservable (f i) := by
    cases i
    · exact hx
    exact hy
  have hu (i : Bool) : DependsOn (f i) (box (d i) : Set Site) := by
    cases i
    · exact hX
    exact hY
  have hs : (↑({false,true} : Finset Bool) : Set Bool).PairwiseDisjoint
      (fun i => StatisticalMechanics.move (o i) (box (4*d i))) := by
    intro i _ j _ hij
    cases i <;> cases j
    · exact (hij rfl).elim
    · exact hd
    · exact hd.symm
    exact (hij rfl).elim
  have hp := h hν {false,true} o d (fun i _ => hr i) hs f
    (fun i _ => hb i) (fun i _ => hu i)
  simpa [o,d,f] using hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Pairing
end
