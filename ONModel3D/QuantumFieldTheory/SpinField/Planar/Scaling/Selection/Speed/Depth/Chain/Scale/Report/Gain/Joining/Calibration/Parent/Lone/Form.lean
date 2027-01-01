module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Applied

/-! Write the retained and vacant terms as the same single-site finite row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Space)
open Acceleration.Cluster (Scheme child child_output child_mem child_injective)
open Register (Packet)
open Turn
open Draw (Marked Mark choices)
open Letter.Period.Magnetic.Packing (Grid)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Slot (Mass Room)
open Precision.Raise (Record child_free child_cover laws applyRows)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ : ℝ} {n m : ℕ}
    {Y M : Finset Site} {D S : Finset (Finset Site)} {z : Site} {i : Grid m}
    (g : Scheme F u r H δ m n) (l : Length F u r δ) (η : Wide)
    (J : Finset (Grid m)) (pad : A) (P L : Site → Word A m → Law A)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Mass F u)

local notation "v" => r*(1/2+δ)

def form (p : Packet H D) (hY : Register.output m D ⊆ Y) (B : Finset ↥Y) :=
  applyRows B (laws J pad P Y p) (laws J pad L Y p)
    (Precision.Raise.raw g η p l.edge (child_free J Y D) l.small l.lattice hY (child_cover J _ _) d U)

variable (p : Packet H D) (hz : Register.output m D ⊆ {z})

def leaf (f : Word A m → ℝ) :=
  ∑ x : Record A p (Precision.Raise.children J {z} D), f (Precision.Raise.word p pad x z) •
    Precision.Raise.raw g η p l.edge (child_free J {z} D) l.small l.lattice hz (child_cover J _ _) d U x

theorem plain (c : ↥({z} : Finset Site) → A) :
    form g l η J pad P L d U p hz ∅ c =
      leaf g l η J pad d U p hz (fun x => (P z x).mass (c ⟨z,mem_singleton_self _⟩)) := by
  unfold form applyRows leaf
  refine sum_congr rfl fun x _ => ?_
  rw [Precision.Raise.kernel,Fintype.prod_unique]
  simp only [notMem_empty,ite_false]
  rfl

theorem change (c : ↥({z} : Finset Site) → A) :
    form g l η J pad P L d U p hz univ c =
      leaf g l η J pad d U p hz (fun x =>
        (P z x).mass (c ⟨z,mem_singleton_self _⟩) - (L z x).mass (c ⟨z,mem_singleton_self _⟩)) := by
  unfold form applyRows leaf
  refine sum_congr rfl fun x _ => ?_
  rw [Precision.Raise.kernel,Fintype.prod_unique]
  simp only [mem_univ,ite_true]
  rfl

theorem original (z : Site) (i : Grid m) (c : ↥({z} : Finset Site) → A) :
    form g l η J pad P L d U (packet g z i).1 (child_output z i).subset ∅ c -
      form g l η J pad P L d U (packet g z i).1 (child_output z i).subset univ c =
    applied g l η z i d U pad (L z) (child_free J {z} (child z i))
      (child_cover J _ _) (c ⟨z,mem_singleton_self _⟩) := by
  rw [plain,change]
  unfold leaf applied
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_smul,sub_sub_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Lone
end
