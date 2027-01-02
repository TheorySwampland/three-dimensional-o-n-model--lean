module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Interval
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Rebase.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common starting depth controls composition prices at signed visits and pays an arbitrary power of the observation scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration

open Filter Finset Network Meet Real
open Network.Flow (Frame Fit)
open Meet.Weight (actual threshold start)
open Reconcile.Projection (ShortRange)
open scoped Classical

variable {g : Filter ℕ} {w J : ℕ → ℝ} {H : ℕ → ℕ}
    {κ : Type} {F : Frame κ} {b l s j : ℕ}
open Depth (move)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (Growth layer)
open Rebase (price)
open Lag.Ordinary (argument)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {D η μ : ℝ}

theorem late (hw : PositiveScale g w) (d : ℕ) (hd : 1 ≤ d) (L : ℕ) :
    ∀ᶠ s in g, ∀ j : ℕ, depth w d s ≤ 2*j → L ≤ j := by
  filter_upwards [hw.window_top.eventually_ge_atTop (↑(2*L:ℕ))] with s hs j hj
  have hx := hs.trans ((le_mul_of_one_le_left ((Nat.cast_nonneg _).trans hs)
    (show (1:ℝ) ≤ d by exact_mod_cast hd)).trans (lower_depth w d s))
  have := Nat.cast_le.mp hx
  omega

theorem rate (hw : PositiveScale g w) (hr : Growth g (fun s => layer (R s)))
    (k M : ℕ) (hη : 0 < η) (hμ : 0 < μ) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, ∀ i : ℤ, ∀ j : ℕ, i.natAbs ≤ j → depth w d s ≤ 2*j →
      price (argument R s i) k ≤ exp (η*j) ∧ 2*exp (-μ*j) ≤ w s^M := by
  obtain ⟨C,hC,hp⟩ := Rebase.mild (Lag.Ordinary.argument_growth hr) k (η/2) (half_pos hη)
  have he : Tendsto (fun j : ℕ => exp (η/2*j)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hη))
  obtain ⟨L,hL⟩ := eventually_atTop.1 (he.eventually_ge_atTop C)
  filter_upwards [eventually_ge_atTop 1,Relay.Era.Window.decay hw (half_pos hμ) (M+1)]
    with d hd ha
  filter_upwards [hp,ha,late hw d hd L,hw.pos,hw.zero.eventually_le_const
    (show (0:ℝ) < 1/2 by norm_num)] with s hs ht hl hn hz i j hi hj
  constructor
  · have h := (Real.le_norm_self _).trans (hs i)
    rw [Meet.Green.discount] at h
    refine h.trans ((mul_le_mul (hL j (hl j hj)) (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hi) (half_pos hη).le))
      (exp_pos _).le (exp_pos _).le).trans_eq ?_)
    rw [← exp_add]
    congr 1
    ring
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr hj
  push_cast at h₀
  have h₁ : -μ*j ≤ -(μ/2)*depth w d s := by
    linarith only [mul_le_mul_of_nonneg_left h₀ hμ.le]
  refine (mul_le_mul_of_nonneg_left ((exp_le_exp.mpr h₁).trans ht) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hn.le _) (by linarith only [hz])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Duration
end
