module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Growth

/-! A record of slope at least one gives a locally integrable inverse-square bound after normalization. Radii below one lattice step use the full first box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume

open Filter MeasureTheory QFTInfra.Foundation Threshold Spatial
open Long.Profile (Selected)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Charge.Tail (radius)
open NearLeg (cast_radius)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {X : Point 2}
    {i m r R : ℕ} {x : Site} {a C t η : ℝ}

def meshRadius (x : Site) := max 1 (radius x)

theorem radius_pos (x : Site) : 0 < meshRadius x := lt_of_lt_of_le zero_lt_one (le_max_left ..)

theorem lattice_le (hν : IsFreeBoundaryState betaChi ν) (x : Site) :
    twoPoint ν x ≤ (1+pointDecayConstant) * boxSum ν (meshRadius x) / (meshRadius x:ℝ)^3 := by
  have hc := pointDecayConstant_pos
  have hp := boxSum_pos hν (meshRadius x)
  by_cases hx : radius x = 0
  · have hu : twoPoint ν x ≤ 1 := (le_abs_self _).trans
      (StatisticalMechanics.PhaseDiagram.abs_spinTwoPoint_le_one ν _)
    rw [meshRadius,hx,max_eq_left (by decide),Nat.cast_one,one_pow,div_one]
    exact hu.trans (one_le_mul_of_one_le_of_one_le (by linarith only [hc]) (one_le_boxSum hν _))
  have hd : 0 < radius x := Nat.pos_of_ne_zero hx
  have h₁ : (meshRadius x:ℝ) ≤ ‖x‖ := by rw [meshRadius,max_eq_right hd,cast_radius]
  exact ((twoPoint_le_axial_of_norm hν h₁).trans
    (axial_upper hν (radius_pos _))).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [] : pointDecayConstant ≤ 1+pointDecayConstant)
        hp.le) (by positivity))

theorem near (hν : IsFreeBoundaryState betaChi ν)
    (hr : Budget.IsRecord (Budget.dyadicLog (boxSum ν)) 1 i)
    (ha : 0 < a) (hl : a * (boxSum ν (2^i) / ((2:ℝ)^i)^3) ≤ axial ν (2^i))
    (hx : meshRadius x ≤ 2^i) :
    twoPoint ν x / axial ν (2^i) ≤
       (2*(1+pointDecayConstant)/a)*((2:ℝ)^i / meshRadius x)^2 := by
  have hc := pointDecayConstant_pos
  have h₀ := radius_pos x
  have hp := boxSum_pos hν (2^i)
  have hh := boxSum_ratio_of_record hν hr zero_le_one h₀ hx
  rw [Real.rpow_one,Real.rpow_one,div_le_iff₀ hp] at hh
  refine (div_le_div_of_nonneg_left (twoPoint_nonneg hν x) (by positivity) hl).trans ?_
  refine (div_le_div_of_nonneg_right (lattice_le hν x) (by positivity)).trans ?_
  refine (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 1+pointDecayConstant))
    (by positivity)) (by positivity)).trans_eq ?_
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Volume
end
