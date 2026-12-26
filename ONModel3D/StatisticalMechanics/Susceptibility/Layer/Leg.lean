module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition

/-! Bound the legs joining the source, the stopping plane and the sink
by box densities at the corresponding separations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer

open QuantumFieldTheory.SpinField
open NonGaussian.Bridge.Prediction (Side level)
open NonGaussian.Threshold (twoPoint_nonneg free_at_chi axial_upper axial_antitone
  twoPoint_le_axial one_le_boxSum boxSum_mono)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Planar.Scaling.Endpoint (layer mirror mirror_adjacent mirror_coord)
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent mem_adjacent)
open PhaseDiagram.Pressure (box_mem_iff)
open Moment (X)
open Mask (G density)

variable {R r : ℕ} {x y : Site}

theorem G_nonneg (x : Site) : 0 ≤ G x := twoPoint_nonneg free_at_chi x

theorem X_one (R : ℕ) : 1 ≤ X R := one_le_boxSum free_at_chi R

theorem density_nonneg (R : ℕ) : 0 ≤ density R :=
  div_nonneg (zero_le_one.trans (X_one R)) (by positivity)

theorem leg (hr : 0 < r) (i : Fin 3) (h : r ≤ (x i).natAbs) :
    G x ≤ pointDecayConstant * density r := by
  rw [density, ← mul_div_assoc]
  exact (twoPoint_le_axial free_at_chi x i).trans
    ((axial_antitone free_at_chi h).trans (axial_upper free_at_chi hr))

theorem sink_leg (hR : 0 < R) (hx : x ∈ box R) (hy : y ∈ adjacent x) :
    G (sink R - y) ≤ pointDecayConstant * density R := by
  have hxy : y 0 ≤ x 0 + 1 := by
    obtain ⟨i, rfl|rfl⟩ := mem_adjacent.mp hy <;>
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply] <;> split <;> omega
  apply leg hR 0
  have h := (box_mem_iff x R).mp hx 0
  rw [Pi.sub_apply, sink, Pi.single_eq_same]
  omega

theorem source_leg (hR : 0 < R) (e : Side) :
    G (sink R) * G (mirror R e 0) ≤ pointDecayConstant ^ 2 * density R ^ 2 := by
  rw [← mul_pow, sq]
  refine mul_le_mul (leg hR 0 ?_) (leg hR e.1 ?_) (G_nonneg _)
    (mul_nonneg pointDecayConstant_pos.le (density_nonneg R))
  · rw [sink, Pi.single_eq_same]
    omega
  have h := mirror_coord R e 0
  simp only [sub_zero, level, Pi.zero_apply, zero_add] at h
  rw [h]
  split <;> omega

theorem mirror_leg (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x)
    (hr : 0 < r) (hd : r ≤ layer R e x + 1) :
    G (mirror R e y - y) ≤ pointDecayConstant * density r := by
  by_cases h : layer R e x = 0
  · have hr' : r = 1 := by omega
    rw [hr', density, Nat.cast_one, one_pow, div_one]
    exact (le_abs_self _).trans ((PhaseDiagram.abs_spinTwoPoint_le_one Mask.ν _).trans
      (one_le_mul_of_one_le_of_one_le (by norm_num [pointDecayConstant]) (X_one 1)))
  exact leg hr e.1 (le_trans (by omega) (mirror_adjacent e hx hy))

/-- A deep layer may exceed the outer radius. Truncate its separation
at the outer radius before comparing the two box sums. -/
theorem deep_leg (hR : 0 < R) (e : Side) (hx : x ∈ box R) (hy : y ∈ adjacent x)
    (h : R ≤ 80 * (layer R e x + 1)) :
    G (mirror R e y - y) ≤ pointDecayConstant * (80^3 * density R) := by
  let d := min R (layer R e x + 1)
  have hd : 0 < d := by unfold d; omega
  have hdR : d ≤ R := min_le_left _ _
  have hXd : X d ≤ X R := boxSum_mono free_at_chi hdR
  have hX : 0 ≤ X R := zero_le_one.trans (X_one _)
  have hp : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 0 < (R : ℝ) := by exact_mod_cast hR
  have hc : (R : ℝ) ≤ 80 * d := by exact_mod_cast (show R ≤ 80 * d by unfold d; omega)
  refine (mirror_leg e hx hy hd (min_le_right _ _)).trans
    (mul_le_mul_of_nonneg_left ?_ pointDecayConstant_pos.le)
  rw [density, density, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ X R * (80 * (d:ℝ)) ^ 3 :=
      mul_le_mul hXd (pow_le_pow_left₀ hq.le hc 3) (by positivity) hX
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Layer
end
