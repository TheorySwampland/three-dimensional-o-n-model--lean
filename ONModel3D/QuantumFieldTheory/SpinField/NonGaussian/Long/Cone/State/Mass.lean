module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Select
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Local.Mean

/-! A fixed part of the normalized row ends near the centre. This prevents the limiting endpoint measure from vanishing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State

open MeasureTheory Filter
open Bridge Threshold
open Bridge.Prediction (observedSites region)
open Relative.Probe (frame)
open Height.Wave (Space)
open Long.Profile (Selected)
open StatisticalMechanics.PhaseDiagram (Pressure.box_mem_iff Pressure.box_card)
open scoped Topology ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v B : ℕ}
  {f w : Space → ℝ} {d η : ℝ}

namespace Arrival

theorem Ready.moment_zero (h : S.Ready M v) (f w : Space → ℝ) :
    S.moment ν v f w 0 = (∑ b, f (place v S.o b.val) * response S.graph S.q S.a b) / S.row v := by
  simp only [moment,pow_zero,integral_const,smul_eq_mul,mul_one,
    Marked.law_real _ _ _ h.intact.nonneg]

theorem place_flat (v : ℕ) (o x : Site) (i : Fin 3) :
    place v o x i = (((x-o) i : ℤ):ℝ)/(2:ℝ)^v := by
  simp only [place,Height.point,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul,Pi.sub_apply,Int.cast_sub]
  ring

theorem place_le {o x : Site} (h : x-o ∈ ONModel3D.box (2^v)) : ‖place v o x‖ ≤ 2 := by
  refine (le_flat _).trans (mul_le_of_le_one_right zero_le_two
    ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_))
  have hb := (Pressure.box_mem_iff _ _).mp h i
  change ‖place v o x i‖ ≤ 1
  rw [place_flat,norm_div,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 2^v),
    div_le_one (by positivity),Real.norm_eq_abs,← Int.cast_abs]
  have hc : |(x-o) i| ≤ ((2^v:ℕ):ℤ) := abs_le.mpr hb
  exact_mod_cast hc

theorem Ready.mass_lower (h : S.Ready M v) (hM : 1 ≤ M) (hd : 0 < d)
    (hl : Height.Local.LowerRow d S.q v S.o) (w : Space → ℝ) :
    d ≤ S.moment ν v (plateau 2) w 0 := by
  rw [h.moment_zero,le_div_iff₀ h.row_pos]
  let T := observedSites S.box (region S.o (2^v))
  have hsub : region S.o (2^v) ⊆ S.box :=
    (Bridge.Prediction.region_mono S.o (Nat.le_mul_of_pos_left _ hM)).trans h.intact.inside
  have hcard : ((2:ℝ)^v)^3 ≤ T.card := by
    have hc : T.card = (2*2^v+1)^3 := by
      rw [← Relative.Probe.points_card,Relative.Probe.lifted_points hsub,region,
        Finset.card_image_of_injective _ (add_right_injective S.o),Pressure.box_card]
    rw [hc]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith only [show (0:ℝ) < 2^v by positivity]) 3
  have hp : (0:ℝ) < ((2:ℝ)^v)^3 := by positivity
  have hb (b : ↥S.box) (hb : b ∈ T) : d * S.row v / ((2:ℝ)^v)^3 ≤ response S.graph S.q S.a b := by
    rw [div_le_iff₀' hp]
    have he := hl S.a b (Relative.Probe.frame_inside _ _ (Bridge.Prediction.region_mono _
      (Nat.le_mul_of_pos_left _ (by norm_num)) ((Bridge.Prediction.mem_observedSites _ _ _).mp hb)))
    rw [Nat.cast_pow,Nat.cast_two] at he
    exact he
  calc
    d * S.row v ≤ T.card • (d * S.row v / ((2:ℝ)^v)^3) := by
      rw [nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ hp,mul_comm]
      exact mul_le_mul_of_nonneg_right hcard (mul_pos hd h.row_pos).le
    _ ≤ ∑ b ∈ T, response S.graph S.q S.a b := Finset.card_nsmul_le_sum _ _ _ hb
    _ = ∑ b ∈ T, plateau 2 (place v S.o b.val) * response S.graph S.q S.a b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [plateau_one (place_le (Bridge.Prediction.mem_region.mp
        ((Bridge.Prediction.mem_observedSites _ _ _).mp hb))),one_mul]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun b _ _ => mul_nonneg (plateau_mem ..).1 (response_nonneg _ _ _ _)

end Arrival

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State
end
