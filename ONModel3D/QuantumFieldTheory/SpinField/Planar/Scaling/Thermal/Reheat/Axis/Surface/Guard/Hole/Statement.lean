module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Hole.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two noisy records on opposite sides of a plane. The comparison is
simultaneous for all panels in a sufficiently large finite volume.
The probability of leaving a much larger cube is uniformly small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard

open Filter StatisticalMechanics PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Threshold (axial boxDensity)
open Critical (pointDecayConstant pointDecayConstant_pos slidingConstant slidingConstant_pos)
open Equator.Arm.Opening.Guard (Flat missing)
open Equator.Window.Ramp (Panel truth)

def Across : Prop :=
  ∀ L c ε : ℝ, 0 < L → 0 < c → 0 < ε → ∃ (η : ℝ) (N : ℕ), 0 < η ∧ ∃ d > (0:ℝ),
    ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ d →
    ∀ X : ℝ, 0 < X → boxSum (XY.freeState β) r ≤ L*X →
      ∀ (o : Site) (J : Finset Site), o 0 = 0 → Flat J →
      ((missing J o (N*r)).card : ℝ) ≤ η * r^2 →
        ∀ᶠ n : ℕ in atTop, ∀ Y Y' : Panel,
          Y.Fits ((move o (box r)).filter fun x => c * r ≤ (x 0 : ℝ)) L →
          Y'.Fits ((move o (box r)).filter fun x => (x 0 : ℝ) ≤ -(c * r)) L →
            UniqueCFT.Entropy.cmi (Equator.Window.Ramp.White.H (sample β n) X)
              Y.read (truth J) Y'.read ≤ ε

namespace Hole

variable {β : ℝ} {ν : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}

theorem axial_scale (hν : Detect.Row β ν) {M r : ℕ} (hM : 0 < M)
    (hr : 0 < r) :
    axial ν (M*r) ≤ pointDecayConstant * slidingConstant * boxSum ν r / (M * (r:ℝ)^3) := by
  have hc := pointDecayConstant_pos
  have hM' : 0 < (M:ℝ) := by positivity
  have hr' : 0 < (r:ℝ) := by positivity
  have hu := hν.boxSum_scale hr (Nat.le_mul_of_pos_left r hM)
  refine (hν.axial_upper (Nat.mul_pos hM hr)).trans ?_
  rw [Nat.cast_mul] at hu ⊢
  calc
    _ = pointDecayConstant * (boxSum ν (M*r) / ((M:ℝ)*r)^2) / ((M:ℝ)*r) := by
      field_simp
    _ ≤ pointDecayConstant * (slidingConstant * (boxSum ν r / (r:ℝ)^2)) / ((M:ℝ)*r) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hc.le) (by positivity)
    _ = _ := by field_simp

variable {η c C : ℝ}

theorem near_lower (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) :
    ∃ K > (0:ℝ), ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ) * Thermal.m β ≤ 1/6 →
      ∀ d ∈ box (2*r), boxSum (XY.freeState β) r ≤ K * (r:ℝ)^3 * twoPoint (XY.freeState β) d := by
  obtain ⟨n,e,hn,he,h⟩ := hg.density hη hc
  refine ⟨216 * (1/e),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n] with r hr β hm d hd
  have hr₀ : 0 < r := hn.trans hr
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr₀
  have hν := Detect.Row.of_band β
  let μ := XY.freeState β
  have hscale : ((3*(2*r):ℕ):ℝ) * Thermal.m β ≤ 1 := by
    push_cast
    linarith only [hm]
  have h₁ : boxDensity μ (3*(2*r)) ≤ (1/e) * axial μ (3*(2*r)) := by
    rw [one_div,inv_mul_eq_div,le_div_iff₀ he,mul_comm]
    exact h _ β.property _ (by omega) hscale
  have h₂ : axial μ (3*(2*r)) ≤ twoPoint μ d :=
    hν.active.magnetic_order.axis_le (NonGaussian.Charge.Cube.l1_le hd)
  have h₃ := hν.boxSum_mono (show r ≤ 3*(2*r) by omega)
  unfold boxDensity at h₁
  rw [div_le_iff₀ (by positivity)] at h₁
  push_cast at h₁
  calc
    boxSum μ r ≤ boxSum μ (3*(2*r)) := h₃
    _ ≤ 1/e * axial μ (3*(2*r)) * (3*(2*(r:ℝ)))^3 := h₁
    _ ≤ 1/e * twoPoint μ d * (3*(2*(r:ℝ)))^3 := by gcongr
    _ = _ := by ring

theorem leave (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ᶠ r : ℕ in atTop, ∀ β : Length.Band, (r:ℝ)*Thermal.m β ≤ 1/6 →
      ∀ d ∈ box (2*r), 12 * axial (XY.freeState β) (N*r) ≤ δ * twoPoint (XY.freeState β) d := by
  obtain ⟨K,hK,h⟩ := near_lower hg hη hc
  have hp := pointDecayConstant_pos
  have hs := slidingConstant_pos
  obtain ⟨N,hN⟩ := exists_nat_ge (12 * (pointDecayConstant * slidingConstant * K) / δ)
  have hN' : 12 * (pointDecayConstant * slidingConstant * K) ≤ δ * ((N:ℝ)+2) := by
    rw [div_le_iff₀ hδ] at hN
    linarith only [hN,hδ]
  refine ⟨N+2,by omega,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with r h hr β hm d hd
  let μ := XY.freeState β
  have hμ := Detect.Row.of_band β
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hg : 0 ≤ twoPoint μ d := hμ.twoPoint_nonneg d
  have h₁ := axial_scale hμ (show 0 < N+2 by omega) hr
  push_cast at h₁
  calc
    12 * axial μ ((N+2)*r) ≤ 12 * (pointDecayConstant * slidingConstant * boxSum μ r /
        (((N:ℝ)+2) * (r:ℝ)^3)) := mul_le_mul_of_nonneg_left h₁ (by norm_num)
    _ ≤ 12 * (pointDecayConstant * slidingConstant * (K * (r:ℝ)^3 * twoPoint μ d) /
        (((N:ℝ)+2) * (r:ℝ)^3)) := by
      have := h β hm d hd
      gcongr
    _ = 12 * (pointDecayConstant * slidingConstant * K) / ((N:ℝ)+2) * twoPoint μ d := by
      field_simp
    _ ≤ δ * twoPoint μ d :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr hN') hg

end Hole

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard
end
