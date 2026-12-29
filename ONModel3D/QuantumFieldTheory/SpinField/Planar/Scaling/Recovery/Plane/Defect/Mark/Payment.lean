module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single

/-! A defect is a real function of the two neighbouring columns on
each side. The aperture weights are summed separately in each time
period, with the same local labels on the single and four-hole boards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Matrix Balance.Heat.Board Balance.Heat.Board.Space
open Balance.Heat.Board.Pillow (Active)
open Balance.Optimize (D E F G twice copies)
open Pressure.Thermal.Stretch
open scoped Classical Kronecker

set_option synthInstance.maxSize 2048

abbrev Record (I : Type) (A : ℕ+) := Fin A.val → Index (D I)

def fee {I : Type} {A : ℕ+} (h : Matrix I I ℝ) (z : Record I A) : ℝ :=
  ∏ j, twice (twice h) (z j).1 (z j).2

variable (d : ℕ+) (L k n : ℕ) (A : ℕ+)
local notation "I" => Active d L n
local notation "S" => A * span L k

def signs (z : Record I A) (s : Bool) : Label n (S).val d :=
  fun i => stack A (span L k) (fun j => Single.marks d L (2*k+1) n (z j).1 (z j).2 s i)

def payment {u : ℕ+} (h : Matrix I I ℝ) (e : Ends n S d u) : ℝ :=
  ∑ z : Record I A, fee h z * fill (signs d L k n A z) e

section Reorder

variable (J : Type)

abbrev JointIndex := Fin A.val → Index (F J)

def distribute : JointIndex A J ≃ (Bool → Bool → Record J A) where
  toFun z r t i := (Single.unpack J (z i).1 r t,Single.unpack J (z i).2 r t)
  invFun y i := ((Single.unpack J).symm (fun r t => (y r t i).1),
    (Single.unpack J).symm (fun r t => (y r t i).2))
  left_inv z := funext fun i => Prod.ext ((Single.unpack J).symm_apply_apply (z i).1)
    ((Single.unpack J).symm_apply_apply (z i).2)
  right_inv y := by
    funext r t i
    simp only [Equiv.apply_symm_apply]

theorem joint_fee (h : Matrix J J ℝ) (z : JointIndex A J) :
    (∏ i, copies h (z i).1 (z i).2) = ∏ r, ∏ t, fee h (distribute A J z r t) := by
  simp_rw [Single.unpack_copies]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_comm

end Reorder

variable (a u c : ℕ+)
local notation "e" => Pillow.outerLabels d a u c L n

def flags (z : JointIndex A I) : Pillow.Tile.Marks n (S).val d :=
  Pillow.Tile.outerMark d a u c (stack A (span L k) (fun i => word L k e (z i)))

theorem flag_eq (z : JointIndex A I) (r t : Bool) :
    (fun s => flags d L k n A a u c z (!s) r t) =
      signs d L k n A (distribute A I z r t) := by
  funext s i τ
  let E : Fin A.val × Fin (span L k).val ≃ Fin (S).val := finProdFinEquiv
  obtain ⟨⟨j,b⟩,rfl⟩ := E.surjective τ
  unfold flags Pillow.Tile.outerMark signs
  rw [Pillow.Tile.outside_tag]
  dsimp only [E]
  erw [stack_apply,stack_apply]
  refine Eq.trans ?_ (congrFun (congrFun
    (Single.unpack_marks d L (2*k+1) n (z j).1 (z j).2 r t s) i) b).symm
  exact Pillow.mark_apply _ d L (2*k+1) n (Pillow.Port.outside d a u c)
    (z j).1.1 (z j).1.2 (z j).2.1 (z j).2.2 (!s) r t i b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
