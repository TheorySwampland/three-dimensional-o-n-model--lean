module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Interpolation


/-! The measured layers use powers beginning at one. Each insertion count uses the same set of scalar evaluations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node

open Finset Reference
open Recovery.Layer.Band.Tree (combine grid child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Update (Layers)
open scoped Classical

variable {A : Type} {m N n d : ℕ}

def flow (H : ℕ → Layers A) (n : ℕ) (t : ℝ) : Layers A :=
  ∑ i : Fin n, t^(i.val+1) • H i.val

theorem energy_flow (H : ℕ → Layers A) (n N : ℕ) (t : ℝ) (x : Word A N) :
    energy (flow H n t) N x = ∑ j ∈ range n, t^(j+1) * energy (H j) N x := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [flow,energy,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := univ (α := Fin n))]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)

def surface (H : ℕ → Layers A) (n s : ℕ) : Word A s → ℝ :=
  ∑ d ∈ range (n+1), Update.Power.extract ((n+1)^2) (n+1)
    (fun t => Update.potential hc hq s d (flow H (n+1) t))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node
end
