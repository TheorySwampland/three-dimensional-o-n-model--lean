module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Compare
import Mathlib.Tactic.Ring

/-! Take finite weighted sums of primitives before any strip or
grid operations. No positivity of the weights is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Finset
open Refined.Valuation (Grid Strips)
open Refined.Refinement (Ignores)

variable {β ι : Type} [Fintype β] [DecidableEq ι] {S U A B : Finset ι}
    {f : β → Finset ι → ℝ} {c : β → ℝ}

def mix (c : β → ℝ) (f : β → Finset ι → ℝ) (S : Finset ι) :=
  ∑ i, c i * f i S

theorem four (c : β → ℝ) (f : β → Finset ι → ℝ) (U A B : Finset ι) :
    Valuation.four (mix c f) U A B = ∑ i, c i * Valuation.four (f i) U A B := by
  simp only [Valuation.four,mix,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]

theorem support (c : β → ℝ) (h : ∀ i, Ignores S (f i)) : Ignores S (mix c f) := by
  intro T
  exact sum_congr rfl (fun i _ => congrArg (c i * ·) (h i T))

theorem strip (a : Strips ι) (c : β → ℝ) (f : β → Finset ι → ℝ) :
    a.project (mix c f) = mix c (fun i => a.project (f i)) := by
  funext S
  simp only [Strips.project,mix,mul_add,mul_sub,mul_sum,sum_add_distrib]
  congr 1
  rw [sum_comm]
  simp only [sum_sub_distrib]

theorem energy (p : Grid ι) (c : β → ℝ) (f : β → Finset ι → ℝ) :
    p.energy (mix c f) = mix c (fun i => p.energy (f i)) := by
  funext S
  simp only [Grid.energy,Grid.project,strip,Pi.sub_apply]
  simp only [mix,Pi.sub_apply,mul_sub,sum_sub_distrib]

variable [Fintype ι]

theorem edge (p : Grid ι) (c : β → ℝ) (f : β → Finset ι → ℝ) (S : Finset ι) :
    Valuation.edge (p.energy (mix c f)) S = ∑ i, c i * Valuation.edge (p.energy (f i)) S := by
  rw [energy,Valuation.edge,four]
  rfl

theorem scaled (p : Grid ι) (c : β → ℝ) (f : β → Finset ι → ℝ) (S : Finset ι) :
    Valuation.edge (p.energy (mix c f)) S / 2 =
      ∑ i, c i * (Valuation.edge (p.energy (f i)) S/2) := by
  rw [edge,sum_div]
  exact sum_congr rfl fun _ _ => mul_div_assoc ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
