module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Overlap

/-! # Choosing the observation and field widths at a fixed power ratio -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {C A : ℝ} {M : ℕ}

def width (M R : ℕ) := R / M^5

theorem large_power (hM : 128 ≤ M) : 64 * M ≤ M^5 := by
  have h₁ : 64 ≤ M^4 :=
    (show 64 ≤ M by omega).trans (Nat.le_self_pow (by decide) M)
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ h₁

theorem width_large {n : ℕ} (hM : 128 ≤ M) (hR : n * M^5 ≤ R) :
    n ≤ width M R :=
  (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < M) _)).mpr hR

theorem width_grows (hM : 128 ≤ M) : Tendsto (width M) atTop atTop :=
  tendsto_atTop.2 fun k => (eventually_ge_atTop (k*M^5)).mono fun _ => width_large hM

theorem width_scale (hM : 128 ≤ M) (hr : 0 < width M R) :
    Scale (width M R) (M * width M R) R where
  pos := hr
  small := Nat.mul_le_mul_right _ hM
  large := by
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ (large_power hM)).trans (Nat.mul_div_le _ _)

theorem width_upper (hM : 128 ≤ M) (hr : 0 < width M R) :
    R ≤ (2 * M^5) * width M R := by
  have hh : R < M^5 * (width M R + 1) :=
    Nat.lt_mul_div_succ _ (pow_pos (by omega : 0 < M) _)
  refine hh.le.trans ?_
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem nodes_card (hM : 128 ≤ M) (hr : 0 < r) (hR : R ≤ 2 * M^5 * r) :
    ((nodes R r).card : ℝ) ≤ 27^3 * (M:ℝ)^15 := by
  have hd : 6 * R / r ≤ 12 * M^5 := by
    have he := Nat.mul_le_mul_left 6 hR
    have hm : 6 * R ≤ 12 * M^5 * r := he.trans_eq (by ring)
    have ht : 6 * R / r ≤ 12 * M^5 * r / r := Nat.div_le_div_right hm
    rwa [Nat.mul_div_cancel _ hr] at ht
  have hr' : 0 < M^5 := pow_pos (by omega : 0 < M) _
  have hc : 2 * (6 * R / r + 1) + 1 ≤ 27 * M^5 := by omega
  rw [nodes, box_card]
  have he : (27 * M^5)^3 = 27^3 * M^15 := by ring
  exact_mod_cast (Nat.pow_le_pow_left hc 3).trans_eq he

theorem width_price (hr : 0 < r) (hM : 0 < M) (hR : M^5 * r ≤ R) :
    25 * (↑(M*r:ℕ) : ℝ) / R ≤ 25 / (M:ℝ)^4 := by
  have hm : (M:ℝ)^5 * r ≤ R := by exact_mod_cast hR
  have hr' : 0 < (R:ℝ) := lt_of_lt_of_le (by positivity) hm
  rw [div_le_div_iff₀ hr' (by positivity), Nat.cast_mul]
  exact le_trans (le_of_eq (by ring : 25 * ((M:ℝ) * r) * M^4 = 25 * ((M:ℝ)^5 * r)))
    (mul_le_mul_of_nonneg_left hm (by norm_num))

def price (C A : ℝ) : ℝ :=
  75 * C * (overlap * A * Real.sqrt Critical.slidingConstant + 27^3)

theorem rate (hν : IsFreeBoundaryState betaChi ν) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hM : 128 ≤ M) (hr : 0 < r) (hl : M^5*r ≤ R) (hu : R ≤ 2*M^5*r) :
    3 * (25 * (↑(M*r:ℕ):ℝ) / R) * C *
      (overlap * (A * Report.unit ν (M*r)) / Report.unit ν r +
        ((nodes R r).card : ℝ) / (M:ℝ)^12) ≤ price C A / M := by
  have hm : 0 < M := by omega
  have hm' : 0 < (M:ℝ) := Nat.cast_pos.mpr hm
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have h₁ := Report.unit_pos hν hr
  have h₂ := Report.unit_pos hν (Nat.mul_pos hm hr)
  have h₃ := overlap_nonneg
  have hi := Dose.unit_scale hν hr (Nat.le_mul_of_pos_left r hm)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ hr'.ne'] at hi
  calc
    _ ≤ 3 * (25 / (M:ℝ)^4) * C *
        (overlap * (A * (Real.sqrt Critical.slidingConstant * (M:ℝ)^3 * Report.unit ν r)) /
          Report.unit ν r + (27^3 * (M:ℝ)^15) / (M:ℝ)^12) := by
      have hc := nodes_card hM hr hu
      have hp := width_price hr hm hl
      gcongr
    _ = _ := by unfold price; field_simp; ring

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
