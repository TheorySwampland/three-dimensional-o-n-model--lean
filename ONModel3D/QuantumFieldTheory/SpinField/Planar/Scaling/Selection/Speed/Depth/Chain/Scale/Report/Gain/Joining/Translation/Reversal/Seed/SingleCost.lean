module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleGrade
import Mathlib.Tactic.Positivity

/-! The cost of a single-word response depends on the column price and the degree, uniformly in the size of the surrounding experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Filter Network Network.Flow MeasureTheory
open scoped Classical Topology
open Scaling.Selection.Letter.Period.Magnetic (N)
open Route.Trace (State Kernels record tracked measurable_tracked)
open Shield.Zoom (Columns)
open Translation (Tilt)

variable {κ : Type} {F : Frame κ} {η θ a : Wide} {u r C : ℝ}
    {A Z : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T : Tilt A) (b₀ : Columns A F u r θ) (I : Type) (z : Z)
    {X U V Y : Finset Site} {t : ℝ} {l : ℕ}
open Route.Trace (used)
open Real (exp)
variable [Fintype I] [DecidableEq I] [Fintype Z]
    {B K : ℝ} (P : Kernels I Z F u r V η θ B C K)
    (ha : η.val < a.val) (hb : a.val < θ.val)
    {n : ℕ} (hy : Y ⊆ X) (hx : X ⊆ V) (w : ↥Y → A)
local notation "D₀" => Record.tighten (record P) ha hb

omit [MeasurableSpace A] [Nonempty A]

def wordCost := max 1 (∑ w, ‖b₀.column w‖)

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem single_bound (h : Y ⊆ V) (i : ℕ) :
    ‖singleRow b₀ I z V Y w i‖ ≤ exp θ.val * wordCost b₀ ^ i := by
  have hp : 1 ≤ wordCost b₀ := le_max_left ..
  rw [singleRow]
  split
  · rename_i he
    subst i
    refine (single_le_sum (f := fun q => ‖b₀.source I z V Y q‖)
      (fun _ _ => norm_nonneg _) (mem_univ w)).trans ((b₀.total I z h).trans ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right ..) _)
      (Real.exp_pos _).le
  rw [norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (zero_le_one.trans hp) _)

open Acceleration.Support (unit)

include hx hy in
theorem single_price (d : Crops (record P) tracked (Label.start z,∅,unit F u r V)) (n : ℕ) :
    ‖(D₀).activation (singleRow b₀ I z V Y w) tracked measurable_tracked X n‖ ≤
      exp θ.val * ((D₀).majorant (wordCost b₀)^2)^n := by
  by_cases hn : X.card ≤ n
  · let x := singleRow b₀ I z V Y w
    let y := (exp θ.val)⁻¹ • x
    have hp : 1 ≤ wordCost b₀ := le_max_left ..
    have h₀ := Real.exp_pos θ.val
    have he : ∀ i, ‖y i‖ ≤ wordCost b₀ ^ (X.card+i) := by
      intro i
      rw [show y i = (exp θ.val)⁻¹ • x i from rfl,norm_smul_of_nonneg (inv_pos.mpr h₀).le,
        inv_mul_le_iff₀ h₀]
      exact (single_bound b₀ I z w (hy.trans hx) i).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp (Nat.le_add_left _ _)) h₀.le)
    have hh := ((d.tighten ha hb).scope X hx).bound (x := y) (y := y)
      (fun i f _ => congrArg (N.eval _ (y i)) (Table.ext fun _ => by rw [N.pre_apply,id_eq]))
      (narrower (Route.Trace.closed P) ha hb) ((d.tighten ha hb).closed _ _)
      measurable_tracked measurable_tracked hp he hn
    change ‖(D₀).activateLinear tracked measurable_tracked X n ((exp θ.val)⁻¹ • x)‖ ≤ _ at hh
    rw [map_smul,norm_smul_of_nonneg (inv_pos.mpr h₀).le,inv_mul_le_iff₀ h₀] at hh
    exact hh
  rw [single_order b₀ I z P ha hb hy hx w (lt_of_not_ge hn),norm_zero]
  exact mul_nonneg (Real.exp_pos _).le (pow_nonneg (sq_nonneg _) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
