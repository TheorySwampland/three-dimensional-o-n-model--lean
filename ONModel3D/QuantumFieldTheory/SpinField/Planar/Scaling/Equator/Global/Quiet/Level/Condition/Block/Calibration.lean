module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Calibration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On cubes with energy at most one the magnetic envelope only
needs to be doubled. Under shrinking, the squared energy decreases
at least as the ninth power of the ratio of radii. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block

open MeasureTheory StatisticalMechanics
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (boxSum_pos boxSum_mono)
open Equator.Window.Bridge (Calibration)
open Equator.Window.Prediction (magnetic_pos magnetic_sq)
open Thermal.Dose (arm)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {m D C ν : ℝ} {s t : ℕ}

theorem energy_mono (hμ : IsFreeBoundaryState betaChi μ) (m : ℝ) :
    Monotone (energy μ m) := by
  intro s t h
  have hs := boxSum_pos hμ s
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr h) le_rfl) _)
    (mul_le_mul_of_nonneg_left (boxSum_mono hμ h) (sq_nonneg _)) (by positivity) (by positivity)

theorem energy_ratio (a : Calibration μ D C ν) (m : ℝ) (h : s ≤ t) :
    energy μ m s ^ 2 ≤ C^4 * (((s:ℝ)+1)/(t+1))^9 * energy μ m t ^ 2 := by
  have hD := zero_lt_one.trans_le a.one
  have he (r : ℕ) : D^4 * energy μ m r ^ 2 =
      m^4 * ((r:ℝ)+1)^12 * (D * Window.Prediction.magnetic μ r)^4 := by
    rw [energy,mul_pow D,
      show Window.Prediction.magnetic μ r ^ 4 = (Window.Prediction.magnetic μ r ^ 2)^2 by ring,
      magnetic_sq a.free]
    field_simp
  have hp := a.profile.compare h (m := 4) (n := 3) (by push_cast; linarith only [a.profile.upper])
  apply le_of_mul_le_mul_left _ (pow_pos hD 4)
  rw [he,mul_left_comm (D^4),he]
  refine (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ m^4 * ((s:ℝ)+1)^12)).trans_eq ?_
  field_simp

theorem doubled (a : Calibration μ D C ν) : Calibration μ (2*D) C ν := by
  have hi := a.profile.initial
  have hd (s : ℕ) : D * Window.Prediction.magnetic μ s ≤ 2*D * Window.Prediction.magnetic μ s := by
    have hp : 0 < D * Window.Prediction.magnetic μ s := a.profile.pos s
    linarith only [hp]
  refine ⟨a.free,by linarith only [a.one],⟨a.profile.one,a.profile.lower,a.profile.upper,
    hi.trans (hd _),fun s => (a.profile.pos s).trans_le (hd s),?_⟩,
    fun s => (a.upper s).trans (hd s)⟩
  intro s t h
  linarith only [a.profile.power h]

theorem field_upper (a : Calibration μ D C ν) (he : energy μ m t ≤ 1) (h : s ≤ t) :
    arm betaChi (box s) 0 + m/2 * boxSum μ s ≤ 2*D * Window.Prediction.magnetic μ s := by
  have hm := magnetic_pos a.free s
  have hx := boxSum_pos a.free s
  have hs := (energy_mono a.free m h).trans he
  have hb : m * boxSum μ s ≤ Window.Prediction.magnetic μ s := by
    refine le_of_sq_le_sq ?_ hm.le
    rw [magnetic_sq a.free,le_div_iff₀ (by positivity)]
    calc
      _ = energy μ m s * boxSum μ s := by unfold energy; ring
      _ ≤ _ := mul_le_of_le_one_left hx.le hs
  have hD : Window.Prediction.magnetic μ s ≤ D * Window.Prediction.magnetic μ s := le_mul_of_one_le_left hm.le a.one
  linarith only [hb,hD,hm,a.upper s]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block
end
