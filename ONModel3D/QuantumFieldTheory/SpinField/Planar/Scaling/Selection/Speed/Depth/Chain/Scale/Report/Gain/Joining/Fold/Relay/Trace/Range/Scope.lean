module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Volume
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! A single polynomial entrance works at either the original depth or the dilated depth. Preserve the exact frame radius at the terminal cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range

open Critical Filter Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Fold.Lag.Axis (scale)
open Fold.Lag.Band (Cut scale_div live_of_scale covered)
open Relay.Layout (level)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {m K T N j C i n d : ℕ}

open Network.Flow.Mark (Book)
open Lag.Axis (spread)

structure Scope (N K T j : ℕ) : Prop where
  positive : 1 ≤ T
  fits : T ≤ j
  start : (j:ℝ)^(4*N+8) ≤ (T:ℝ)^K

theorem scope (hK : 4*N+9 ≤ K) (C : ℕ) :
    ∀ᶠ j : ℕ in atTop, ∀ T, j ≤ T → T ≤ C*j → Scope N K T (C*j) := by
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop (C^(4*N+8))] with j hj hc T h₁ h₂
  refine ⟨hj.trans h₁,h₂,?_⟩
  have ht : 1 ≤ T := hj.trans h₁
  rw [Nat.cast_mul,mul_pow]
  refine le_trans ?_ (pow_le_pow_right₀ (Nat.one_le_cast.mpr ht) hK)
  rw [show 4*N+9 = (4*N+8)+1 by omega,pow_succ (T:ℝ) (4*N+8)]
  rw [mul_comm ((C:ℝ)^(4*N+8))]
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h₁) _)
    (by exact_mod_cast hc.trans h₁) (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)

variable {A : Type} [Fintype A] {Q : Channel (width m) A} {R ρ : Spacing} {B : ℕ}
    {b : Book κ} {ε : ℝ} {p : Site}

local notation "r" => scale F (i+n*F.long) T

theorem build (hs : Scope N K T j) (hF : F.period = (width m:ℝ))
    (h : Available Q N j B R ρ F b ε)
    (hc : Cut F K T i n) (hp : ‖p‖ + 6*(scale F i T).val ≤ Layout.size m j) :
    Layout.Context Q N j B n p R ρ F b ε r := by
  apply h (hs.start.trans hc.start.2)
  · rw [spread,← hF]
    exact (Lag.Band.below_top F _ _).trans (pow_le_pow_right₀ F.period_gt.le hs.fits)
  rwa [spread]

theorem volume (hB : F.ratio.val = (B:ℝ)) (hd : (d:ℝ) ≤ 6*F.period*(scale F i T).val) :
    (d:ℝ)^3 ≤ (6*F.period)^3*Relay.volume B (r).val n := by
  rw [Relay.volume,← mul_pow,mul_comm (r).val,← hB]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 3
  rw [← spread F i T n] at hd
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Range
end
