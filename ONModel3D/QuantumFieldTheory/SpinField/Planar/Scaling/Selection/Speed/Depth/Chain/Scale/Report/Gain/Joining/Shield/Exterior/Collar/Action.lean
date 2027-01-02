module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Collar.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Union.Tensor
import Mathlib.Tactic.Positivity

/-! Move one step from a wider input price to a narrower output price. Each input may have arbitrarily many marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar

open Finset Filter Network Network.Flow
open Network.Flow.Mark.Tree (nodes nodes_join)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Channel damp drop price_damp)
open Precision.Circuit.Board (RoomFor)
open Precision.Seed (Bare)
open Translation.Reversal.Direct
open Activation.Route.Trace (enlarge measurable_enlarge)
open Slot (price price_pos)
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {r u B : ℝ} {a b η θ : Wide}
    {X Y V L R : Finset Site}

set_option maxHeartbeats 900000
set_option maxRecDepth 4096

structure Step (η θ : Wide) where
  a : Wide
  b : Wide
  lower : η.val < b.val
  less : b.val < a.val
  upper : a.val ≤ θ.val

namespace Step

open Acceleration.Start (measurable_damp damp_bound damp_loss factor factor_one)
variable (s : Step η θ)

def hold (hx : X ⊆ L) : Channel (Fiber F u r X) (Fiber F u r L) 1 where
  run w := damp F (s.a.val-s.b.val) w.val • N.dirac (enlarge hx w)
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul,N.eval_dirac]
    exact ((measurable_damp F _).comp measurable_subtypeVal).mul
      ((Table.measurable f).comp (measurable_enlarge hx))
  nonneg := zero_le_one
  cost w := by
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (damp_bound F
      (sub_nonneg.mpr s.less.le) _)).trans (N.norm_dirac_le _)

def bound (B : ℝ) (L : Finset Site) (i : ℕ) : ℝ :=
  let n := (L.card+1:ℕ)
  n * factor B ((s.a.val-s.b.val)*n) ^ (i+1)

def move (D : Program F u r η θ B) (hx : X ⊆ L) (i : ℕ) :
    Channel (Fiber F u r X) (Fiber F u r L) (s.bound B L i) where
  run w := damp F (s.a.val-s.b.val) w.val • (plain (D L)).run s.b i (enlarge hx w)
  test f := by
    simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    exact ((measurable_damp F _).comp measurable_subtypeVal).mul
      (((plain (D L)).test s.b i f).comp (measurable_enlarge hx))
  nonneg := by
    let n := (L.card+1:ℕ)
    have hd := mul_pos (sub_pos.mpr s.less) (Nat.cast_pos.mpr (Nat.succ_pos L.card) :
      (0:ℝ) < n)
    exact mul_nonneg (Nat.cast_nonneg n) (pow_nonneg
      (zero_le_one.trans (factor_one (D L).one hd)) _)
  cost w := by
    let n := (L.card+1:ℕ)
    let d := (s.a.val-s.b.val)*n
    have hn : 0 < n := Nat.succ_pos _
    have hd : 0 < d := mul_pos (sub_pos.mpr s.less) (Nat.cast_pos.mpr hn)
    have he : d/n = s.a.val-s.b.val := mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hn).ne'
    have ht := damp_loss (D L).one hd hn (Nat.le_succ L.card) F w.val i
    rw [he] at ht
    have hp : 0 ≤ damp F (s.a.val-s.b.val) w.val := (Real.exp_pos _).le
    rw [norm_smul_of_nonneg hp]
    exact (mul_le_mul_of_nonneg_left ((plain (D L)).cost s.b s.lower.le
      (s.less.le.trans s.upper) i (enlarge hx w)) hp).trans ht

end Step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior.Collar
end
