module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Pack
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The remote wall dominates every local screen up to the prescribed
fraction of the displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

structure Scale (F : Frame) (R C : ℝ) (K N : ℕ) : Prop where
  length : 10^6 ≤ exp F.t
  radius : 10^6 ≤ R
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)
  ratio : 20000*(K:ℝ) ≤ C
  pos : 1 ≤ C
  small : (N:ℝ) ≤ exp F.t

namespace Scale

variable {K N : ℕ} (s : Scale F R C K N)
include s

theorem wall_range :
    (wall F R:ℝ) ∈ Icc (R*exp F.t/200) (R*exp F.t/100) := by
  have hp : 10^6*10^6 ≤ R*exp F.t := mul_le_mul s.radius s.length
    (by norm_num) (le_trans (by norm_num) s.radius)
  exact ⟨by unfold wall; linarith only [hp,Nat.lt_floor_add_one (R*exp F.t/100)],
    Nat.floor_le (by linarith only [hp])⟩

theorem separated (hz : R = ‖F.position z‖) :
    10*((wall F R:ℝ)+wall F R) < ‖z‖ := by
  rw [Frame.position_norm,eq_div_iff (exp_pos _).ne'] at hz
  linarith only [s.wall_range.2,hz,mul_pos
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) s.radius) (exp_pos F.t)]

theorem start (hk : 1 ≤ k) : N ≤ screen F k := by
  have e : Window F k := ⟨s.length,hk,s.smooth⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  linarith only [s.small,e.screen_range.1,le_mul_of_one_le_left (exp_pos F.t).le hk,exp_pos F.t]

theorem room (hk : 1 ≤ k) (hx : k ≤ R/C) : K * screen F k ≤ wall F R := by
  have e : Window F k := ⟨s.length,hk,s.smooth⟩
  have hp := zero_lt_one.trans_le s.pos
  have hu := (le_div_iff₀ hp).mp hx
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul]
  have hK : 0 ≤ (K:ℝ) := Nat.cast_nonneg _
  have hy := (mul_le_mul_of_nonneg_left s.ratio (zero_le_one.trans hk)).trans hu
  linarith only [s.wall_range.1,mul_le_mul_of_nonneg_left e.screen_range.2 hK,
    mul_le_mul_of_nonneg_right hy (exp_pos F.t).le,
    mul_nonneg (mul_nonneg hK (zero_le_one.trans hk)) (exp_pos F.t).le]

theorem fraction (hk : 1 ≤ k) :
    (screen F k:ℝ)/wall F R ≤ 20000*k/R := by
  have e : Window F k := ⟨s.length,hk,s.smooth⟩
  have hr := lt_of_lt_of_le (by norm_num : (0:ℝ) < 10^6) s.radius
  have hw : 0 < (wall F R:ℝ) := lt_of_lt_of_le (by positivity) s.wall_range.1
  rw [div_le_div_iff₀ hw hr]
  linarith only [mul_le_mul_of_nonneg_right e.screen_range.2 hr.le,
    mul_le_mul_of_nonneg_left s.wall_range.1 (zero_le_one.trans hk),
    mul_pos (mul_pos (zero_lt_one.trans_le hk) (exp_pos F.t)) hr]

end Scale

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
