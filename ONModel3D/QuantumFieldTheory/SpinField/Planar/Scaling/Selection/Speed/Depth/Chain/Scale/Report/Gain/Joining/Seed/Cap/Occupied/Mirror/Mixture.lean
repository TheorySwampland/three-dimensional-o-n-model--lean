module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Word

/-! Sum the private choices with their actual physical weights in every cell of the unmarked chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] {m : ℕ} {V : Finset Site}
    {E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P]

def mixture (q : Word A m → E) (t : Site → Word A m → ℝ) (i : Site) :=
  ∑ w, t i w • q w

def fee (t : Site → Word A m → ℝ) (x : ↥V → Word A m) :=
  ∏ i, t i.val (x i)

theorem weighted (O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) P)
    (q : Word A m → E) (t : Site → Word A m → ℝ) :
    O (fun i => mixture q t i.val) =
      ∑ x : ↥V → Word A m, fee t x • O (fun i => q (x i)) := by
  rw [show (fun i : ↥V => mixture q t i.val) =
    (fun i : ↥V => ∑ w : Word A m, t i.val w • q w) from rfl,
    O.map_sum (fun i w => t i.val w • q w)]
  exact sum_congr rfl fun x _ => O.map_smul_univ (fun i => t i.val (x i)) (fun i => q (x i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
