module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Channel

/-! A single fine schedule gives every coarser jet after the deterministic price change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Start (damp damp_bound measurable_damp width width_step width_lower
  width_upper width_zero drop Source Channel)
open Acceleration.Support (Fiber Space)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X : Finset Site}
    {η θ a b : Wide} {l k m n : ℕ}
    (D : Bare F u r X η θ B)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Source F u r θ V)
    (I : Inputs V (N (Mark F u r X))) (v : V)

def adjust (hm : m ≤ n) (hk : k ≤ m) :=
  reprice F u r X (Finset Site)
    (wide D.room (max_le_max hm (le_refl X.card)) (hk.trans (le_max_left ..)))

theorem Natural.jet (h : D.Natural) (hm : m ≤ n) (hk : k ≤ m) (l j : ℕ) :
    D.adjust hm hk (Seed.jet (D.operation n) (I l) k j (fun _ => v)) =
      Seed.jet (D.operation m) (I l) k j (fun _ => v) := by
  induction k generalizing j with
  | zero =>
    simp only [Seed.jet,adjust,width_zero]
    exact reprice_self θ _
  | succ k ih =>
    have hh := max_le_max hm (le_refl X.card)
    have hk' : k < max m X.card := hk.trans (le_max_left ..)
    rw [Seed.next,Seed.next,map_add,map_smul,map_sum]
    refine congrArg₂ (· + ·) (congrArg (_ • ·) ?_) (Finset.sum_congr rfl fun i _ => ?_)
    · rw [← ih (Nat.le_of_succ_le hk)]
      exact D.relax hh hk' _
    rw [← ih (Nat.le_of_succ_le hk)]
    simp only [operation,dite_eq_left hk',dite_eq_left (hk'.trans_le hh)]
    exact Natural.channel D h (le_max_right ..) hh hk' i _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare
end
