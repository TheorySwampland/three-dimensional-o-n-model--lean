module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup.Fill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Kernel

/-! Expand the actual perturbed channel only at parents outside the retained and occupied regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup

open Finset Acceleration Turn
open Register (Geometry Packet lattice contact_iff)
open Draw (Marked Mark output Choice markedPackets mem_markedPackets Agrees Includes Available
  attached splits mem_splits fuse exteriorSet combined ensemble outside)
open Translation.Packet (packets packets_eq mem_packets)
open Translation.Vacuum (blocks distant)
open Stress.Fixed.Construction.Mesh.Root
open Precision.Count (Connected)
open Lift (marker)
open scoped Classical

variable {H r u δ : ℝ} {m : ℕ} {M A U B X Y : Finset Site}
    {S D P T V W : Finset (Finset Site)} {p q : Marked}

variable (K L : Site → ℝ)

def coefficient (B X : Finset Site) (y : Site) :=
  if y ∈ X then K y - L y else if y ∈ B then K y else L y

def channel (A B X : Finset Site) := ∏ y ∈ A, coefficient K L B X y

def active (B X : Finset Site) := ∏ y ∈ B, if y ∈ X then K y - L y else K y

theorem expand_one (A B : Finset Site) :
    ∏ y ∈ A, K y = ∑ X ∈ (A \ B).powerset, channel K L A B X := by
  let U := A \ B
  have hu : U ⊆ A := sdiff_subset
  have hh : (∏ y ∈ U, K y) = ∑ X ∈ U.powerset,
      (∏ y ∈ X, (K y - L y)) * ∏ y ∈ U \ X, L y := by
    simpa only [sub_add_cancel] using prod_add (fun y => K y - L y) L U
  rw [← prod_sdiff hu,hh,mul_sum]
  refine sum_congr rfl fun X hX => ?_
  have hx : X ⊆ U := mem_powerset.mp hX
  rw [channel,← prod_sdiff hu,← prod_sdiff hx,mul_comm (∏ y ∈ U \ X, _)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun y hy => ?_)
    (congrArg₂ (· * ·) (prod_congr rfl fun y hy => ?_) (prod_congr rfl fun y hy => ?_))
  · obtain ⟨hy,h₀⟩ := mem_sdiff.mp hy
    have hb : y ∈ B := Classical.byContradiction fun h => h₀ (mem_sdiff.mpr ⟨hy,h⟩)
    simp only [coefficient,ite_eq_right (fun h => h₀ (hx h)),ite_eq_left hb]
  · simp only [coefficient,ite_eq_left hy]
  obtain ⟨hy,hx⟩ := mem_sdiff.mp hy
  simp only [coefficient,ite_eq_right hx,ite_eq_right (mem_sdiff.mp hy).2]

theorem completed (A M X B : Finset Site) :
    channel K L A (M ∪ B) X = channel K L A (M ∪ (B ∪ X)) X := by
  refine prod_congr rfl fun y _ => ?_
  by_cases h : y ∈ X <;> simp [coefficient,h]

open UniqueCFT.Report (Law)
variable {C : Type} [Fintype C] (R Q : Site → Law C) (a : Site → C)

theorem activated (B X : Finset Site) :
    active (fun y => (R y).mass (a y)) (fun y => (Q y).mass (a y)) B X =
      Raise.kernel (Raise.marked B X) (fun i => R i.val) (fun i => Q i.val)
        (fun i => a i.val) := by
  rw [active,← prod_attach]
  refine prod_congr rfl fun i _ => ?_
  simp [Raise.marked]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Regroup
end
