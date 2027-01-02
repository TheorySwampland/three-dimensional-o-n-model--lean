module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Slot.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shell.Tally
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Restore the scalar row of a shell tally before any infinite sum. The shell cost and the integration factor leave the geometric factor three quarters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot

open Filter Finset MeasureTheory Network
open Network.Flow (Frame Wide Symbol Weight)
open Fold.Time
open Touch.Halo (slot slot_pull)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 210000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5000

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type} {F : Frame κ} {o : F.Tables} {δ τ : ℝ} {a b : P → ℝ}
    {Y : F.Quantity o P} {e : P → ℤ}

variable (h : Margin F δ)
    (hr : Timed F (Time.discount F δ) (stretch b) (Y.pull Prod.fst measurable_fst))
    (S : F.Quantity o (Q × ℕ)) (c : Weight Q)
    (G : F.Quantity o ℕ) (hG : G.weight = Weight.one) {f : P → Q}
    (hf : Measurable f) (hY : Y.weight = Weight.one)
    (T : F.Tables) (u : Wide) (p : P)

def coefficient (q : Q) (j : ℕ) :=
  (1/2:ℝ)^j * c.level u q * (Shell.term S c G hG).map T (u,q,j)

def readings : Slots (P × ℕ) :=
  (hr.left_weigh (Shell.row S c G hG hf) (Symbol.pull_one hY _ _)).map T

theorem entry (n : ℤ) (j : ℕ) :
    coefficient S c G hG T u (f p) j * slot hr T u n (p,j) =
      (Time.discount F δ)^n.natAbs * b p *
        ((3/4:ℝ)^j * readings hr S c G hG hf hY T (u,n,p,j)) * c.level u (f p) := by
  have hw : (Y.pull Prod.fst measurable_fst).weight.level u (p,j) = 1 := by
    change Y.weight.level u p = 1
    rw [hY,Weight.one_level]
  have hv : readings hr S c G hG hf hY T (u,n,p,j) =
      (Shell.term S c G hG).map T (u,f p,j) * hr.map T (u,n,p,j) := by
    change repeatAt (P × ℕ) ((Shell.row S c G hG hf).map T) (u,n,p,j) * _ = _
    rw [repeat_apply]
    change 1 * (Shell.term S c G hG).map T (u,f p,j) * _ = _
    rw [one_mul]
    rfl
  rw [coefficient,slot,hw,hv,stretch,show (3/4:ℝ)^j = (1/2:ℝ)^j * (3/2:ℝ)^j by
    rw [← mul_pow]; norm_num]
  dsimp only
  ring

theorem summable_readings (x : Slots (P × ℕ)) (n : ℤ) :
    Summable (fun j : ℕ => (3/4:ℝ)^j * x (u,n,p,j)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).mul_right ‖x‖)
    fun j => ?_
  rw [norm_mul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Table.norm_eval_le _ _) (by positivity)

theorem slot_apply_tally (n : ℤ) :
    HasSum (fun j : ℕ => coefficient S c G hG T u (f p) j * slot hr T u n (p,j))
      (slot (Shell.apply_tally h hr S c G hG hf hY) T u n p) := by
  let x := readings hr S c G hG hf hY T
  have hs := (summable_readings u p x n).hasSum
  change HasSum _ ((Time.discount F δ)^n.natAbs * b p * (shell_price b).op x (u,n,p) *
    c.level u (f p))
  rw [Priced.op_apply]
  change HasSum _ ((Time.discount F δ)^n.natAbs * b p *
    (∫ j : ℕ, (3/4:ℝ)^j * x (u,n,p,j) ∂Measure.count) * c.level u (f p))
  rw [Flow.count_series hs]
  exact ((hs.mul_left _).mul_right _).congr_fun (entry hr S c G hG hf hY T u p n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Slot
end
