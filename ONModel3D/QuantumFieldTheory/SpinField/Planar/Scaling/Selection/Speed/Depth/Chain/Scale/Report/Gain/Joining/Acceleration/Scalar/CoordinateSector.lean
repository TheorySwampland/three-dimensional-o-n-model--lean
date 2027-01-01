module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Reading

/-! Recover a single closed sector along a trajectory at any
stopping mask, without assuming a symmetry of the entire family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped NNReal ENNReal
open Acceleration.Bundle (Sheet get repeatAlong)
variable {ι : Type} {B C : ℝ} {n : ℕ} {i : ι}

variable {M : ℕ} {b D γ L s r : ℝ} {d : Data E F}
    {P : AddSubgroup E} {Q : AddSubgroup F}

variable {seed : ι → ℝ → F → E} {step : ℝ → E → E}


namespace Common

variable (p : Common M C b D γ L s r d seed step)
    {t : ℝ} {m : ℕ → Bool}


theorem coordinate_sector (h : p.Reads t) (hd : Sustains d P Q)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set F)) (i : ι)
    (hi : ∀ y ∈ Q, seed i t y ∈ P) (hl : ∀ x ∈ P, step t x ∈ P)
    (m : ℕ → Bool) : p.input m t i ∈ Q ∧ ∀ j, p.activity m t i j ∈ P :=
  p.curve.sector h.disk m (atIndex_sustains i hd)
    (atIndex_closed i hP) (atIndex_closed i hQ) (atIndex_parallel i hi)
    (atIndex_parallel (f := fun _ : ι => step) i hl)

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
