module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Raw
import Mathlib.Tactic.Ring

/-! The absolute row, including every allowed input column weight, is multiplicative on separated packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Vacuum (pieces distant)
open Translation.Packet (Reading labels packets mem_packets total value)
open Stress.Fixed.Construction.Mesh.Root
open Shield.Frontier.Letter (Mesh Register)
open Precision.Count (Connected)
open scoped Classical Topology
open Real (exp)
open Filter Metric

variable {m j n N ℓ k p : ℕ} {H r u δ s B c v : ℝ} {t : ℂ}
    {U U' : ℕ → Finset Site} {M X W : Finset Site}
    {D S P V : Finset (Finset Site)} {z b : Reading}
    {q q' : ℂ → Reading} {w : ℕ → Finset Site → ℂ}
    {R : Register Site}

open Translation.Packet (allowance capacity weight)
open Precision.Count (constant fee fee_pos degree neighbors)
variable {L D₀ a K C κ ρ : ℝ}

variable {g : Finset Site → ℂ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {a₀ : Finset Site → ℂ} {f : Finset Site → E} {Y Z : Finset Site}

open Reference.Gas (difference)
variable {X₀ : Finset Site}



variable {P₀ Q A₀ B₀ : Finset Site}

theorem raw_union (hH : 0 ≤ H) (hd : (lattice H).Apart X Y) :
    raw H L D₀ j (X ∪ Y) = raw H L D₀ j X * raw H L D₀ j Y := by
  rw [raw,Shield.Final.split_union hH hd,prod_union (Shield.Final.split_disjoint hH hd)]
  rfl

theorem row_union (hH : 0 ≤ H) (hd : (lattice H).Apart X Y)
    (hr : Regular t (gas H z) (X ∪ Y)) :
    row t (gas H z) (raw H L D₀ j) (X ∪ Y) =
      row t (gas H z) (raw H L D₀ j) X * row t (gas H z) (raw H L D₀ j) Y := by
  rw [row,row,row,Shield.Final.rectangle (Shield.Final.disjoint hd),sum_mul]
  refine sum_congr rfl fun A ha => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have hu := mem_powerset.mp ha
  have hv := mem_powerset.mp hb
  rw [raw_union hH (hd.restrict hu hv),column_union hH hd hu hv hr,norm_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
