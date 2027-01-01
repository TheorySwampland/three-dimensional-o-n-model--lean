module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Distant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep one explicit allowance for each endpoint. The
diagonal exponent is small enough to absorb its inverse
power of the inner cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Diagonal

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Metric
variable {x y c : Point 2} {τ δ m n r₀ v ε H A E J K h : ℝ}

open Equator.Quiet.Profile (codim)
open Source.Lattice (chartDecay chartDecay_pos)
variable {d : Point 2} {B G : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ C₀ L M T : ℝ}
open Peak (Sample)
open Peak.Exchange (band band_mono)

variable {x₀ q b ρ : ℝ}

def fee (B : ℝ) := (34+2)+(B^3*16+1)

structure Budget (L T J n q v δ : ℝ) : Prop where
  deep : 80 ≤ n
  small : v ≤ n/8
  sensor : L*(4*n)+16*n-q/4 ≤ -(2*v)
  center : L*v+n/100-n/16 ≤ -(2*v)
  near : L*v-δ*n/8 ≤ -(2*v)
  remote : T*v-δ*n/8 ≤ -(2*v)
  contact : J*v-q/4 ≤ -(2*v)

namespace Budget

variable (b₀ : Budget L T J n q v δ)
include b₀

theorem small_factor (hu : u^(-τ) ≤ exp (n/100)) :
    u^(-τ)+1+2*(2*exp (4*n))^4 ≤ 34*exp (16*n) := by
  have h₁ := hu.trans (exp_le_exp.mpr (show n/100 ≤ 16*n by linarith only [b₀.deep]))
  have h₂ : 1 ≤ exp (16*n) := one_le_exp (by linarith only [b₀.deep])
  rw [mul_pow,← exp_natCast_mul]
  norm_num
  rw [show 4*(4*n) = 16*n by ring]
  linarith only [h₁,h₂]

theorem sensor_bound (hu : u^(-τ) ≤ exp (n/100)) :
    sensorLoss u τ (exp (L*(4*n))) (exp (-(q/2))) n ≤ 34*exp (-(2*v)) := by
  unfold sensorLoss
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (b₀.small_factor hu) (exp_pos _).le)
      (by positivity : 0 ≤ exp (-(q/2))^(1/2:ℝ))).trans ?_
  rw [← exp_mul,mul_left_comm (exp _) (34:ℝ),mul_assoc (34:ℝ),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [b₀.sensor])) (by norm_num)

theorem center_bound (hu : u^(-τ) ≤ exp (n/100)) :
    centerLoss u τ (exp (L*v)) n ≤ 2*exp (-(2*v)) := by
  have hh : u^(-τ)+1 ≤ 2*exp (n/100) := by
    linarith only [hu,one_le_exp (by linarith only [b₀.deep] : 0 ≤ n/100)]
  unfold centerLoss
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (exp_pos _).le)
    (exp_pos _).le).trans ?_
  rw [mul_left_comm (exp _) (2:ℝ),mul_assoc (2:ℝ),← exp_add,← exp_add]
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [b₀.center])) zero_le_two

theorem far_bound (hb : 1 ≤ B) :
    farLoss B (exp (L*v)) (exp (T*v)) n δ ≤ (B^3*16+1)*exp (-(2*v)) := by
  have hp := zero_le_one.trans hb
  unfold farLoss
  rw [add_mul,add_mul,one_mul,mul_right_comm (B^3),mul_assoc (B^3*16),← exp_add,← exp_add]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (by linarith only [b₀.remote])) (by positivity))
    (exp_le_exp.mpr (by linarith only [b₀.near]))

theorem total (hb : 1 ≤ B) (hu : u^(-τ) ≤ exp (n/100)) :
    price u n τ δ (exp (-(q/2))) B (exp (L*v)) (exp (T*v)) (exp (L*(4*n))) ≤
      fee B * exp (-(2*v)) := by
  rw [price,fee,add_mul,add_mul]
  exact add_le_add (add_le_add (b₀.sensor_bound hu) (b₀.center_bound hu)) (b₀.far_bound hb)

theorem mass_bound : exp (J*v)*exp (-(q/2))^(1/2:ℝ) ≤ exp (-(2*v)) := by
  rw [← exp_mul,← exp_add,exp_le_exp]
  linarith only [b₀.contact]

end Budget

end Diagonal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
