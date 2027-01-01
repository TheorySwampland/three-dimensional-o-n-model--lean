module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Bound
import Mathlib.Tactic.Positivity

/-! Use a single geometric majorant for every class of activated sites. -/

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

variable {T : Reading W} (sites : W → Finset Site)

variable {C : ℝ}
open Real (exp)
open Acceleration.Start (count_bound)

def majorant (C : ℝ) := 2*(2*D.unitCost C)

theorem majorant_one (hC : 1 ≤ C) : 1 ≤ D.majorant C :=
  one_le_mul_of_one_le_of_one_le one_le_two
    (one_le_mul_of_one_le_of_one_le one_le_two (D.unitCost_one hC))

theorem reverse_bound (hC : 1 ≤ C) (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i)) (n : ℕ) :
    ‖D.reverse x n‖ ≤ D.majorant C^X.card * D.majorant C^n := by
  have hu := zero_le_one.trans (D.unitCost_one hC)
  rw [← pow_add]
  refine le_trans ?_ (pow_le_pow_right₀ (D.majorant_one hC)
    (show max n X.card ≤ X.card+n by omega))
  simp only [reverse,Precision.Shuffle.coefficient,Precision.Shuffle.final,
    Precision.Shuffle.evaluate,splitAt,one_pow,one_smul]
  refine count_bound (mul_nonneg zero_le_two hu) (le_max_left ..) _ fun l hl => ?_
  exact count_bound hu ((Nat.sub_le n l).trans (le_max_left ..)) _ fun _ hk =>
    D.one_bound x hC hx hl hk

theorem active_bound (hs : Measurable sites) (hC : 1 ≤ C)
    (hx : ∀ i, ‖x i‖ ≤ C^(X.card+i)) (Y : Finset Site) (n : ℕ) :
    ‖D.activation x sites hs Y n‖ ≤ D.majorant C^X.card * D.majorant C^n := by
  have h : ‖part sites hs Y‖ ≤ 1 := N.norm_push_le _ _ _ _ _ _
  exact ((part sites hs Y).le_opNorm _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (D.reverse_bound x hC hx n))

end Activation.Record

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
