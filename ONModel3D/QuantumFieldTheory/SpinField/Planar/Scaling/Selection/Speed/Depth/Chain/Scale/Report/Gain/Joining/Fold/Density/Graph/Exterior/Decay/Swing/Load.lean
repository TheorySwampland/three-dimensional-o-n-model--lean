module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Control.Load
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Transfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the padded word and retain the same shell discount in the joined and vacant costs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing

open Filter Finset Asymptotics Meet Network
open Network.Flow (Frame Tuning Wide Sphere pad)
open Network.Flow.Mark (Space Book)
open Selection.Path Selection.Path.Series
open Move Secant PowerSeries WordJet
open Meet.Resolvent (Sequence)
open Real (log exp)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ}
    {A B C₀ C W : ℝ} {v : Flow.Family} {g : Sphere} {k j n T M : ℕ}

local notation "P" => Flow.load F.ratio.val F.cost

def amount (F : Frame κ) := F.cost + Flow.markPrice F.ratio.val + 1

def rate (F : Frame κ) (C₀ : ℝ) := |F.bound| + amount F*C₀

theorem amount_one (F : Frame κ) : 1 ≤ amount F :=
  le_add_of_nonneg_left (add_nonneg F.cost_pos.le (Flow.markPrice_pos F.ratio.property).le)

theorem positive (F : Frame κ) (hc : 1 ≤ C₀) : 0 ≤ rate F C₀ :=
  add_nonneg (abs_nonneg _) (mul_nonneg (zero_le_one.trans (amount_one F)) (zero_le_one.trans hc))

theorem factor {H R : ℝ} (hh : 0 < H) (hn : (n:ℝ) ≤ R) : H^n ≤ exp (H*R) := by
  have he := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp H)
  refine (pow_le_pow_left₀ hh.le he n).trans ?_
  rw [← Real.exp_natCast_mul,Real.exp_le_exp,mul_comm]
  exact mul_le_mul_of_nonneg_left hn hh.le

theorem pad_price (u : Wide) (hs : F.diagram.size v ≤ C₀*W) :
    P u.val v ≤ exp (amount F*C₀*W) := by
  change Flow.expense F.ratio.val v.2 ≤ C₀*W at hs
  have hh := (Flow.Room.item_expense F.ratio.val v).trans hs
  have h₁ := factor F.cost_pos ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans hh)
  have h₂ := factor (Flow.markPrice_pos F.ratio.property)
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hh)
  have h₃ : u.val * Flow.expense F.ratio.val v.2 ≤ C₀*W :=
    (mul_le_of_le_one_left (Flow.size_pos _ _).le u.le_one).trans hs
  refine (mul_le_mul (mul_le_mul h₁ h₂ (pow_pos (Flow.markPrice_pos F.ratio.property) _).le
    (Real.exp_pos _).le) (Real.exp_le_exp.mpr h₃) (Real.exp_pos _).le
      (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq ?_
  rw [← Real.exp_add,← Real.exp_add,amount]
  congr 1
  ring

theorem bound (F : Frame κ) (hw : 1 ≤ W) : F.bound ≤ exp (|F.bound| * W) :=
  (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) hw).trans
    ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))

theorem product (u : Wide) (hw : 1 ≤ W) (hs : F.diagram.size v ≤ C₀*W) :
    F.bound * P u.val v ≤ exp (rate F C₀*W) := by
  refine (mul_le_mul (bound F hw) (pad_price u hs)
    (Flow.load_pos F.ratio.property F.cost_pos _ _).le (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add,rate,add_mul]

theorem charges (u : Wide) (hf : Flow.Fit F) (ha : Flow.Room.Ample F N F.bound)
    (hC : 1 ≤ C₀) (hw : 1 ≤ W) (hs : F.diagram.size (pad v g) ≤ C₀*W)
    (i : Fin F.ends.count) (j : ℕ) :
    exp (log 2*j) * P u.val (Flow.join v (F.crown i ((v,g),j))) ≤ exp (rate F C₀*W) ∧
    exp (log 2*j) * P u.val (F.crown i ((v,g),j)) ≤ exp (rate F C₀*W) := by
  obtain ⟨hj,hv⟩ := Control.loads u hf ha v g i j
  refine ⟨hj.trans (product u hw hs),hv.trans ((bound F hw).trans (Real.exp_le_exp.mpr ?_))⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg (zero_le_one.trans (amount_one F)) (zero_le_one.trans hC))) (zero_le_one.trans hw)

theorem old (u : Wide) (ha : Flow.Room.Ample F N F.bound)
    (hw : 1 ≤ W) (hs : F.diagram.size (pad v g) ≤ C₀*W) :
    exp (log 2*(0:ℕ)) * P u.val v ≤ exp (rate F C₀*W) :=
  (Control.charged (n := 0) u (ha.drop v g (by simp [Flow.Frame.puff]))).trans (product u hw hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Swing
end
