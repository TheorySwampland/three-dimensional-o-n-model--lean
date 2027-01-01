module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Correction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Scale.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Increasing the local modulus and the counterterm increases the charge by at most the same factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Equator.Quiet.Profile.Insertion
open Source.Expansion (Schedule)
variable {p : Pricing ν K} {T : Rate ν} {D₀ A : ℝ}

theorem fee_linear (p : Pricing ν K) (T : Rate ν) (M A H α c : ℝ) :
    Short.fee p T M A (H*c) α =
      Short.fee p T M A 0 α + (Short.fee p T M A H α - Short.fee p T M A 0 α)*c := by
  unfold Short.fee Short.coefficient Short.band
  ring

def inflate (S : Schedule ν K) (y : ℝ) (hy : 1 ≤ y) : Schedule ν K :=
  {S with D := S.D*y, H := S.H*y, holder := mul_nonneg S.holder (zero_le_one.trans hy)}

theorem increase (S : Schedule ν K) (hc : 0 ≤ S.C) (hy : 1 ≤ c) :
    let T := inflate S c hy
    T.full ≤ S.full*c ∧ T.fee ≤ S.fee*c := by
  intro T
  have he := Source.Tail.Scale.counter S hy
  have hq : T.Q ≤ S.Q*c := he
  have hf := Short.fee_nonneg S.P S.T S.field hc S.pos S.holder S.exponent.1
  have hg := Short.fee_nonneg T.P T.T T.field (show 0 ≤ T.C from hc) T.pos T.holder T.exponent.1
  have hz := Short.fee_nonneg S.P S.T S.field hc S.pos (by norm_num : (0:ℝ) ≤ 0) S.exponent.1
  have hs : 0 ≤ Short.scalar S.P S.T S.C := by
    have ha := S.P.wall.pos
    unfold Short.scalar
    positivity
  have hi : Short.fee T.P T.T T.C T.K T.H T.σ ≤ Short.fee S.P S.T S.C S.K S.H S.σ*c := by
    change Short.fee S.P S.T S.C S.K (S.H*c) S.σ ≤ _
    rw [fee_linear]
    linarith only [mul_le_mul_of_nonneg_left hy hz]
  constructor
  · rw [Schedule.full,Schedule.full,Source.Expansion.wallCharge,Source.Expansion.wallCharge,
      abs_of_nonneg (add_nonneg (show 0 ≤ Short.scalar T.P T.T T.C from hs) hg),
      abs_of_nonneg (add_nonneg hs hf),add_mul]
    refine add_le_add ?_ ?_
    · change 2 * (Short.scalar S.P S.T S.C + Short.fee T.P T.T T.C T.K T.H T.σ) ≤ _
      linarith only [hi,mul_le_mul_of_nonneg_left hy hs]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg _)
  rw [Schedule.fee,Schedule.fee,Source.Expansion.errorCost,Source.Expansion.errorCost,
    Source.Expansion.change,Source.Expansion.change,abs_of_nonneg hg,abs_of_nonneg hf,add_mul]
  refine add_le_add (by linarith only [hi]) ?_
  have h := add_pos S.P.opening_pos S.P.crossing_pos
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq S.field) h.le).trans_eq
    (by change _ = S.Q*K*(S.P.opening+S.P.crossing)*c; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
