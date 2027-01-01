module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Expense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Part
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Output

/-! The part depending on the unmarked input only has a fixed
cost after restoring the unmarked output of the packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Letter.Period.Magnetic.Packing (Grid)
open Cluster (Scheme)
open Precision.Activity (size)
open Precision.Lift (size_sum restoreSum restoreSum_cost restoreSum_total)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ q Z : ℝ}
    {m n : ℕ} (g : Scheme F u r H δ m n) (l : Length F u r δ)
    (η : Wide) (z : Site) (S : Finset (Grid m)) (p : Law A)
    (d : Entries A F (r*(1/2+δ)) r) (U : A → Slot.Mass F u)
    (pad : A) (K : Word A m → Law A) (x : Bundle.Pair F u r)

def fee (F : Frame κ) (η : Wide) (r : ℝ) (S : Finset (Grid m))
    (U : A → Slot.Mass F u) (n : ℕ) :=
  2 * (∑ i : Grid m, charge F η r S i U) +
    (Fintype.card (Grid m):ℝ) * Cluster.overhead F η n m

def ordinary (q : ℝ) :=
  restoreSum p (∑ i, old g l η z S i (bare d p) U pad K) (∑ i, part g η z i q x)

theorem ordinary_sum :
    ∑ a, ordinary g l η z S p d U pad K x q a = ∑ i, part g η z i q x :=
  restoreSum_total _ _ _

theorem ordinary_cost (hq : 1 ≤ q) (hx : ‖x‖ ≤ Z)
    (ht : ∀ y : Site, size (bare d p {y}) ≤ Z) :
    size (ordinary g l η z S p d U pad K x q) ≤ fee F η r S U n * Z := by
  refine (restoreSum_cost _ _ _).trans ?_
  rw [fee,add_mul,mul_assoc,Finset.sum_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ zero_le_two) (parts_bound g η z x hq hx)
  exact (size_sum _ _).trans (sum_le_sum fun i _ => budget g l η z S i d U p ht pad K)

theorem add_size {E : Type} [NormedAddCommGroup E] (a b : A → E) :
    size (a+b) ≤ size a + size b := by
  rw [size,size,size,← sum_add_distrib]
  exact sum_le_sum fun i _ => norm_add_le (a i) (b i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
