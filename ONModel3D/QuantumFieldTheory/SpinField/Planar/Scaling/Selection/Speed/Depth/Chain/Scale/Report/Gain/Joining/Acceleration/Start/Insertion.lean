module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Exact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Width

/-! The coefficients of one position-resolved insertion, with input and output measured at the same width. Weight is lowered before inserting so the bound extends to a normal graph measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

open MeasureTheory
open Support (Carrier Fiber Space point)
open Letter.Period.Magnetic (N)
open Network.Flow.Slot (price price_pos)

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X Y : Finset Site}
    {η θ : Wide}


variable {B : ℝ}

structure Insertion (F : Frame κ) (u r : ℝ) (X : Finset Site) (η θ : Wide) (B : ℝ) where
  run : Wide → ℕ → Token F u r X → N (Token F u r X)
  one : 1 ≤ B
  room : η.val < θ.val
  test : ∀ a i f, Measurable fun w => N.eval _ (run a i w) f
  support : ∀ a i w, run a i w ∈ grade F u r X ((tag w).card + 1)
  cost : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
    ‖run a i w‖ ≤ (X.card + Slot.size F (chart w).val) * B^(i+1)

namespace Insertion

variable (D : Insertion F u r X η θ B)

def channel (hx : X.card ≤ n) (hk : k < n) (i : ℕ) :
    Channel (Token F u r X) (Token F u r X) (n * factor B (θ.val-η.val) ^ (i+1)) where
  run w := damp F ((θ.val-η.val)/n) (chart w).val • D.run (width D.room n (k+1)) i w
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp _ _).comp (measurable_subtypeVal.comp measurable_chart)).mul
      (D.test _ _ _)
  nonneg := by
    have := factor_one D.one (sub_pos.mpr D.room)
    positivity
  cost w := by
    have hp : 0 ≤ damp F ((θ.val-η.val)/n) (chart w).val := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left
      (D.cost _ (width_lower ..) (width_upper ..) _ _) hp).trans
      (damp_loss D.one (sub_pos.mpr D.room) (Nat.zero_lt_of_lt hk) hx _ _ _)

theorem channel_mem (hx : X.card ≤ n) (hk : k < n) (i : ℕ)
    {μ : N (Token F u r X)} (hμ : μ ∈ grade F u r X l) :
    (D.channel hx hk i).push μ ∈ grade F u r X (l+1) := by
  intro f hf
  rw [Channel.push_eval]
  apply hμ
  intro w hw
  change N.eval _ (damp F ((θ.val-η.val)/n) (chart w).val •
    D.run (width D.room n (k+1)) i w) f = 0
  rw [map_smul,_root_.smul_apply]
  exact smul_eq_zero_of_right _ (D.support _ i w f (fun x h => hf x
    (h.trans (Nat.succ_le_succ hw))))

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
