module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Neighborhood

/-! Discharge both the infinite background and the finite
terminal condition at each coordinate. A closed real sector
may be imposed at the same time. -/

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


theorem background (h : p.Reads t) (i : ι) :
    Background (seed i t) (fun _ => step t) (p.input full t i) (p.activity full t i) :=
  ⟨h.first full i,fun j => h.next full i j rfl⟩

theorem stopped (h : p.Reads t) (i : ι) (m : ℕ) :
    p.activity (stop m) t i 0 = seed i t (p.input (stop m) t i) ∧
      (∀ j < m, p.activity (stop m) t i (j+1) = step t (p.activity (stop m) t i j)) ∧
      d.Q m (p.activity (stop m) t i m) = 0 :=
  ⟨h.first _ _,fun j hj => h.next _ _ j (decide_eq_true hj),
    congrArg (fun x : Sheet ι F => x i) (p.curve.terminal h.disk m)⟩

theorem sector (h : p.Reads t) (hd : Sustains d P Q)
    (hP : IsClosed (P : Set E)) (hQ : IsClosed (Q : Set F))
    (hi : ∀ i, ∀ y ∈ Q, seed i t y ∈ P) (hl : ∀ x ∈ P, step t x ∈ P)
    (m : ℕ → Bool) (i : ι) :
    p.input m t i ∈ Q ∧ ∀ j, p.activity m t i j ∈ P := by
  have hh := p.curve.sector h.disk m (every_sustains ι hd)
    (every_closed ι hP) (every_closed ι hQ) (every_parallel hi)
    (every_parallel (f := fun _ : ι => step) (fun _ => hl))
  exact ⟨hh.1 i,fun j => hh.2 j i⟩

end Common

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
