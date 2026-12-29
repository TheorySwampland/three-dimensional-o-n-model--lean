module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Axis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Coordinates on a sloped segment

Both normalized coordinates are expressed in units of horizontal
distance along the graph. Multiplying by the stretch gives an
actual rotation and translation of the sampled lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {c C D : ℝ}

variable {R e x y t u a δ m k : ℝ} {g : ℝ → ℝ}

structure Line where
  start : ℝ
  intercept : ℝ
  slope : ℝ

namespace Line

variable (P : Line)

def height (x : ℝ) := P.intercept + P.slope * (x - P.start)

def stretch := Real.sqrt (1 + P.slope^2)

def normal (z : ℂ) := (z.im - P.height z.re) / (1 + P.slope^2)

def along (z : ℂ) := z.re - P.start + P.slope * P.normal z

def place (z : ℂ) := Complex.mk (P.along z * P.stretch) (P.normal z * P.stretch)

theorem stretch_sq : P.stretch^2 = 1 + P.slope^2 := Real.sq_sqrt (by positivity)

theorem stretch_one : 1 ≤ P.stretch := by
  unfold stretch
  exact Real.one_le_sqrt.mpr (by linarith only [sq_nonneg P.slope])

theorem stretch_pos : 0 < P.stretch := zero_lt_one.trans_le P.stretch_one

theorem stretch_le (hm : |P.slope| ≤ 200) : P.stretch ≤ 201 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at h
  nlinarith only [h,P.stretch_sq]

theorem continuous_normal : Continuous P.normal := by
  unfold normal height
  fun_prop

theorem continuous_along : Continuous P.along := by
  unfold along
  exact (Complex.continuous_re.sub continuous_const).add
    (continuous_const.mul P.continuous_normal)

theorem normal_neg (z : ℂ) : P.normal z < 0 ↔ z.im < P.height z.re := by
  rw [normal,div_lt_iff₀ (by positivity),zero_mul,sub_lt_zero]

theorem normal_abs (z : ℂ) : |P.normal z| ≤ |z.im - P.height z.re| := by
  rw [normal,abs_div,abs_of_pos (show 0 < 1 + P.slope^2 by positivity)]
  exact div_le_self (abs_nonneg _) (by linarith only [sq_nonneg P.slope])

theorem recover_re (z : ℂ) : z.re - P.start = P.along z - P.slope * P.normal z :=
  (add_sub_cancel_right ..).symm

theorem recover_im (z : ℂ) : z.im - P.intercept = P.slope * P.along z + P.normal z := by
  unfold along normal height
  have h : 0 < 1 + P.slope^2 := by positivity
  field_simp
  ring

def direction : Circle := ⟨Complex.mk (1 / P.stretch) (-P.slope / P.stretch),by
  change Complex.mk _ _ ∈ Metric.sphere (0:ℂ) 1
  rw [Metric.mem_sphere,dist_zero_right]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm,Complex.normSq_apply]
  change (1 / P.stretch)*(1 / P.stretch) + (-P.slope / P.stretch)*(-P.slope / P.stretch)
    = (1:ℝ)^2
  have h := P.stretch_pos
  field_simp
  linarith only [P.stretch_sq]⟩

theorem rigid : Front.Rigid P.place := by
  refine ⟨-rotation P.direction (Complex.mk P.start P.intercept),P.direction,fun z => ?_⟩
  have hh := P.stretch_pos
  have hp : 0 < 1 + P.slope^2 := by positivity
  rw [rotation_apply,rotation_apply]
  apply Complex.ext
  · simp only [place,direction,Complex.add_re,Complex.neg_re,Complex.mul_re]
    unfold along normal height
    field_simp
    rw [P.stretch_sq]
    ring
  simp only [place,direction,Complex.add_im,Complex.neg_im,Complex.mul_im]
  unfold normal height
  field_simp
  rw [P.stretch_sq]
  ring

end Line

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Cap
end
