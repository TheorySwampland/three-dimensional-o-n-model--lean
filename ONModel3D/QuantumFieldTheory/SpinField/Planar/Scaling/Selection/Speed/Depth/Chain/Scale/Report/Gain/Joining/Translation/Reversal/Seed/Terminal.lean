module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Jet

/-! Move each term to the terminal width before comparing the two schedules. The remaining factor is exactly the power of the total degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical Topology

namespace Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested)
open Acceleration.Start (Channel damp damp_bound width_lower width_upper width_zero price_damp)
open Slot (price price_pos)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ a b c : Wide} {B : ℝ} {X : Finset Site} {n k m j l : ℕ}
    (D : Record F W η θ B X)

open Precision.Shuffle (advance follows splitAt coefficient sign)
variable (x : ℕ → N W) (t : ℝ)

def exit (n k : ℕ) : N W →ₗ[ℝ] N W :=
  (D.lower (show η.val ≤ (D.level n k).val from width_lower ..)).toLinearMap

def reverse (l : ℕ) := Precision.Shuffle.coefficient 1 (D.exit l) (D.history x l) l

theorem exit_history (hd : D.closed) (hm : m ≤ n) (hk : k ≤ m) (l j : ℕ) :
    D.exit n k (D.history x n l k j) = D.exit m k (D.history x m l k j) := by
  rw [← D.history_lower x hd hm hk l j]
  exact (D.lower_trans _ _ _).symm

theorem recovered (hd : D.closed) (hm : m ≤ n) :
    Precision.Shuffle.coefficient t (D.exit n) (D.physical x t n) m = t^m • D.reverse x m := by
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,Precision.Shuffle.evaluate,
    physical,map_smul,one_pow,one_smul,splitAt,smul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun k hk => ?_
  have ha := mem_range.mp hi
  have hb := mem_range.mp hk
  rw [D.exit_history x hd hm (by omega : k ≤ m),smul_comm (sign k),smul_smul,
    ← pow_add,Nat.sub_add_cancel (by omega : i ≤ m)]

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
