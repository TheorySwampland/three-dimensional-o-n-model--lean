module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Roster.Batch

/-! Pass the full-support condition through the first packet expansion while retaining the original far summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch

open Finset Acceleration Turn Precision.Circuit
open Letter.Period.Magnetic.Packing (Grid)
open Stress.Fixed.Construction.Mesh.Root
open Register (Geometry)
open Translation.Packet (packets mem_packets)
open Board (available)
open Regroup (options mem_options Far together)
open Draw (Marked Choice)
open Transmit (Scope target)
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {B U A Z M X : Finset Site}
    {T : Finset (Finset Site)} {p : Marked}

variable (s : Scope m U A B Z M)
    (hp : p.1 ∈ packets H (available H U B))
    (ht : T ∈ packets H (available H A (target m M p)))
    (c : Choice m H (labels H U) T)
    (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c)

set_option maxHeartbeats 750000

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Roster (Words readRow)
open Translation.Vacuum (distant)

variable {C : Type} [Fintype C] (pad : C)
    (P L : Site → Word C m → Law C)
    (f : Finset (Finset Site) → Words C U → Words C A → ℝ)
    (g : Geometry m H r u δ)
    (hX : X ⊆ Z)

def selected (X : Finset Site) (D : Finset (Finset Site)) (x : Words C U) (z : Words C A) :=
  if X ⊆ Register.support D then f D x z else 0


include s hp ht g hX in
theorem selected_row :
    readRow pad P L (selected f X) p c M =
      if X ⊆ Register.support p.1 then readRow pad P L f p c M else 0 := by
  have hc (v : ↥(options m (A \ M) p)) (w : Far m (A \ M) c) :=
    active_iff s hp ht c v w g hX
  by_cases hx : X ⊆ Register.support p.1
  · simp only [readRow,Regroup.activatedSum,selected,hc,hx,ite_true]
  · simp only [readRow,Regroup.activatedSum,selected,hc,hx,ite_false,smul_zero,
      sum_const_zero]

local notation "E₀" => labels H U
local notation "D₀" => packets H (available H U B)
local notation "S₀" => packets H (available H A (target m M p))

include s hp g hX in
theorem selected_sum :
    (∑ T ∈ S₀, ∑ c : Choice m H E₀ T,
      Draw.cost c • readRow pad P L (selected f X) p c M) =
      if X ⊆ Register.support p.1 then ∑ T ∈ S₀, ∑ c : Choice m H E₀ T,
      Draw.cost c • readRow pad P L f p c M else 0 := by
  by_cases hx : X ⊆ Register.support p.1
  · rw [ite_eq_left hx]
    exact sum_congr rfl fun T ht => sum_congr rfl fun c _ => by
      rw [selected_row s hp ht c pad P L f g hX,ite_eq_left hx]
  rw [ite_eq_right hx]
  refine sum_eq_zero fun T ht => sum_eq_zero fun c _ => ?_
  rw [selected_row s hp ht c pad P L f g hX,ite_eq_right hx,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Switch
end
