module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Grade.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Flow


/-! At every posterior order the extensive response is a sum over parent sites, with a normalized coefficient for each child test. -/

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

open PowerSeries WordJet
open Meet.Taylor (kernel table response)

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {K : Channel (width m) A} {q : Letters A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)

def charge (N d : ℕ) (z : Site) (H : Layers A) :=
  ((d:ℝ)+1)⁻¹ • Update.vary hc hq N d (fun _ => H) (sprout m N z H)

def term (H : ℕ → Layers A) (n N : ℕ) (z : Site) : Word A N → ℝ :=
  ∑ d ∈ range (n+1), Update.Power.extract ((n+1)^2) (n+1)
    (fun t => charge hc hq N d z (flow H (n+1) t))

def prediction (H : ℕ → Layers A) (N : ℕ) (y : Word A N) :=
  Grade.mean ((table q hq (box (combine N m))).posterior
    (kernel (Meet.Terminal.support hc N)) y) (weight H (combine N m))

theorem prediction_one (H : ℕ → Layers A) (N : ℕ) (y : Word A N) :
    constantCoeff (prediction hc hq H N y) = 1 :=
  Grade.constant_mean _ (weight_one _ _)

theorem charge_sum (H : Layers A) (N d : ℕ) (y : Word A N) :
    coeff d (response ((table q hq (box (combine N m))).posterior
      (kernel (Meet.Terminal.support hc N)) y)
      (energy H (combine N m)) (energy H (combine N m))) / (d+1:ℝ) =
      ∑ z : ↥(box N), charge hc hq N d z.val H y := by
  rw [div_eq_inv_mul,← Meet.Coefficient.backward_apply]
  change ((d:ℝ)+1)⁻¹ * Update.vary hc hq N d (fun _ => H) (energy H (combine N m)) y = _
  rw [sprout_sum H m N,map_sum,Finset.sum_apply,Finset.mul_sum]
  rfl

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem path_energy (H : ℕ → Layers A) (n N : ℕ) (t : ℝ) :
    Grade.path n (energySeries H N) t = energy (flow H n t) N := by
  funext x
  simp only [Grade.path,Grade.curve,energy_succ,energy_flow]

theorem predicted (H : ℕ → Layers A) (n N : ℕ) (y : Word A N) :
    coeff (n+1) (logOf (prediction hc hq H N y)) =
      ∑ z : ↥(box N), term hc hq H n N z.val y := by
  unfold prediction weight
  rw [Grade.log_expansion _ (energy_zero H _)]
  simp only [path_energy,charge_sum hc hq,term,Update.Power.extract,Finset.sum_apply,
    Pi.smul_apply,smul_sum]
  rw [sum_comm (s := univ (α := ↥(box N)))]
  exact sum_congr rfl fun _ _ => sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Node
end
