module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Draw.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Iteration.Transfer

/-! One common tape realizes the projected source and the paired redraw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial

open Reference
open Recovery.Letter (Word)
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

/-- Uniform data for one type of corrected channel. The first transition
has block radius zero, since the fine letters have already been grouped. -/
structure Settings where
  s : ℕ
  p : ℕ
  N : ℕ
  core : ℕ
  start : ℕ
  κ : ℝ
  c : ℝ
  D : ℝ
  P : ℝ
  d : ℝ
  count : 0 < N
  floor : 0 < κ
  guard : 0 < c
  bound : 0 ≤ D
  rate : 0 < d

variable {U V : Type} [Nonempty U] [Fintype U] [MeasurableSpace U]
    [Nonempty V] [Fintype V] [MeasurableSpace V]

def Linked (a : Settings) (m : ℕ) (u : Letters U) (F : ∀ k, Word U k → ℝ)
    (v : Letters V) (G : ∀ k, Word V k → ℝ) : Prop :=
  ∀ L L' R : ℕ, a.start ≤ L → Radius (width m) L' L → a.core*L^4 ≤ R →
    ∃ (Ω Θ C E : Type) (_ : Fintype Ω) (_ : Fintype Θ) (_ : Fintype C)
      (J : Joint Ω Θ U V (2*width m*R) R) (W : Draw.Tape Ω Θ U V C E a.s m R)
      (l : ℕ) (b H ε : ℝ), l ≤ 2*L ∧ L ≤ a.N*l ∧
      W.Presents J u v F a.p l L' L a.κ a.D ∧ W.Guarded J a.p l a.c a.D ∧
      J.Projected v G L b H ε ∧ H ∈ Set.Icc 0 a.P ∧ ε ∈ Set.Icc 0 (a.P*exp (-(a.d*L)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial
end
