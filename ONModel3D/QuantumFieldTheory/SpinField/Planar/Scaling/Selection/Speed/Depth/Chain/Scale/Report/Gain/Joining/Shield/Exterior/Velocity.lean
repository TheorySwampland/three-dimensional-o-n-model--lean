module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Difference

/-! Apply the exterior map to every coefficient of a global reading. All contributions from the full generator cancel exactly, including interactions at the edge of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset
open Precision.Shuffle (splitAt)
open scoped Classical

variable {E G : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup G] [Module ℝ G]
    (D : ℕ → E →ₗ[ℝ] E) (L : ℕ → G →ₗ[ℝ] G)
    (A : G →ₗ[ℝ] E)

def transport (x : ℕ → G) (n : ℕ) := splitAt n fun i j => change D L A i (x j)

theorem transport_zero (x : ℕ → G) : transport D L A x 0 = A (x 0) := by
  simp [transport,splitAt,change]

theorem transport_step {x : ℕ → G} (hx : evolves L x) : evolves D (transport D L A x) := by
  intro n
  rw [transport,Precision.Shuffle.derivative]
  have hs (i j : ℕ) :
      ((i+1:ℕ):ℝ) • change D L A (i+1) (x j) +
        ((j+1:ℕ):ℝ) • change D L A i (x (j+1)) =
        splitAt i (fun p q => D p (change D L A q (x j))) -
        splitAt i (fun p q => change D L A p (L q (x j))) +
        splitAt j (fun p q => change D L A i (L p (x q))) := by
    rw [change_step,← map_smul,hx]
    simp only [splitAt,map_sum]
  have ho (F G H : ℕ → ℕ → E) :
      splitAt n (fun i j => F i j - G i j + H i j) =
        splitAt n F - splitAt n G + splitAt n H := by
    simp only [splitAt,sum_add_distrib,sum_sub_distrib]
  simp only [hs]
  rw [ho,Precision.Shuffle.group n (fun p q j => D p (change D L A q (x j))),
    Precision.Shuffle.group n (fun p q j => change D L A p (L q (x j))),sub_add_cancel]
  simp only [transport,splitAt,map_sum]

theorem unique {x y : ℕ → E} (hx : evolves D x) (hy : evolves D y)
    (he : x 0 = y 0) (n : ℕ) : x n = y n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => exact he
    | succ n =>
      apply (smul_right_injective E (Nat.cast_pos.mpr (Nat.succ_pos n) : (0:ℝ) < _).ne')
      change ((n+1:ℕ):ℝ) • x (n+1) = ((n+1:ℕ):ℝ) • y (n+1)
      rw [hx,hy]
      exact sum_congr rfl fun i _ => congrArg _ (ih (n-i) (by omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
