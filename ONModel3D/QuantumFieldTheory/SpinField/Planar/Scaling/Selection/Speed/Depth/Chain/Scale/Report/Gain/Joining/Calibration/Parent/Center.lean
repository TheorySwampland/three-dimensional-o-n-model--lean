module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Ready.Step

/-! Outside the enlarged active region the occupied letter of
the input is invisible to the channel, so its variation cancels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Report (zone)
open Cluster (child Scheme)
open Register (Packet)
open Precision.Raise (word)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {κ A : Type} {F : Frame κ} {u r H δ t : ℝ} {m n : ℕ}
    (z : Site) (S : Finset (Grid m)) (i : Grid m) (h : Packet H (child z i)) (a : A)

def Central [Fintype A] (S : Finset (Grid m)) (K : Word A m → Law A) : Prop :=
  ∀ x y, (∀ i ∈ S, x i = y i) → K x = K y

theorem is_central [Fintype A] {K : Site → Word A m → Law A} (ht : 0 ≤ t) (hu : t < 1/2)
    (hc : Carrier.Spin.Central m (Gap.Local.border m t) K) :
    Central (zone m t) (K 0) := by
  intro w v hw
  refine hc _ _ _ (fun j hj => hw j ?_)
  rw [Gap.Local.exact_radius m ht hu] at hj
  refine (Letter.Period.Magnetic.Report.zone_iff ht _).mpr fun k => ?_
  have hh := (box_mem_iff _ _).mp hj k
  refine le_trans ?_ (Nat.floor_le (show 0 ≤ t * width m by positivity))
  exact_mod_cast (abs_le.mpr hh)

variable [Fintype A] (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)
    {K : Word A m → Law A} (c : A)
local notation "J" => Fin (Finset.card (free z S i))

theorem cancel (p : Law A) (x : Site) :
    ∑ b : A, marked d p {x} (fun _ => b) = 0 := by
  refine Eq.trans ?_ (Precision.Activity.sum_residue (reference p {x}) (d {x}))
  exact Fintype.sum_equiv (Equiv.funUnique _ _).symm _ _ fun _ => rfl

theorem unused (p : Law A) (hc : Central S K) (hi : i ∉ S) :
    old g l η z S i (marked d p) U a K c = 0 := by
  rw [split_sum]
  refine sum_eq_zero fun w _ => ?_
  let read (b : A) : Word A m := word (packet g z i).1 a (B := free z S i) (fun _ _ => b,w) z
  have he (b : A) : K (read b) = K (read a) := by
    refine hc _ _ fun j hj => ?_
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact (ordinary_word z S i (packet g z i).1 a (fun _ _ => b,w) j hji hj).trans
      (ordinary_word z S i (packet g z i).1 a (fun _ _ => a,w) j hji hj).symm
  change (∑ b : A, (K (read b)).mass c •
    assembly g l η z S i (U ∘ w) (marked d p {address z i} (fun _ => b))) = _
  simp only [he,← Finset.smul_sum,← map_sum,cancel,map_zero,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
