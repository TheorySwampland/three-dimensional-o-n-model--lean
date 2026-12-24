module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Density
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Log

/-! The fixed shift limit in xy-threshold/separation.md (4) along
the entire cofinite filter, including sinks off the coordinate axes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
open Critical (spinTwoPoint_displacement spinTwoPoint_decay pointDecayConstant
  pointDecayConstant_pos)
open Charge.Tail (radius radius_le radius_sub)
open scoped Topology

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem escaping : Tendsto radius cofinite atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  change {z | n ≤ radius z}ᶜ.Finite
  exact (box n).finite_toSet.subset fun z hz => radius_le.mp (le_of_not_ge hz)

theorem remote_zero (hν : IsFreeBoundaryState β ν) :
    Tendsto (twoPoint ν) cofinite (𝓝 0) := by
  have ht : Tendsto (fun z => 1 + (radius z:ℝ)) cofinite atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one)
      (tendsto_natCast_atTop_atTop.comp escaping)
  refine squeeze_zero (twoPoint_nonneg hν) ?_ (ht.const_div_atTop 375)
  intro z
  simpa only [← radius_sub,sub_zero,twoPoint_eq] using ((state_of_free hν).point z).2

private theorem difference (hν : IsFreeBoundaryState β ν)
    {w b : Site} {n : ℕ} (hn : 0 < n) (hb : 4*(n:ℝ) + 10 * dist w 0 ≤ dist b 0) :
    |twoPoint ν (b+w) - twoPoint ν b| ≤
      (5 * dist w 0 * pointDecayConstant + 1) * (boxSum ν n / (n:ℝ)^4) := by
  have hp := pointDecayConstant_pos
  have hx := boxSum_pos hν n
  let M := pointDecayConstant * boxSum ν n / (n:ℝ)^3
  have hM : 0 ≤ M := by unfold M; positivity
  obtain ⟨hr,hs,_⟩ := reflected hν
  have h := spinTwoPoint_displacement hr hs (twoPoint_nonneg hν) hM
    (fun y hy => spinTwoPoint_decay hr hs (twoPoint_nonneg hν) hn hy) hb
  refine h.trans ?_
  calc
    _ ≤ 5 * dist w 0 * (M / n) := by gcongr; linarith
    _ = 5 * dist w 0 * pointDecayConstant * (boxSum ν n / (n:ℝ)^4) := by
      unfold M; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem shift (hν : IsFreeBoundaryState β ν) (w : Site) :
    Tendsto (fun b => twoPoint ν (b+w) / twoPoint ν b) cofinite (𝓝 1) := by
  let K := 5 * dist w 0 * pointDecayConstant + 1
  have hp := pointDecayConstant_pos
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun b => radius b / 8) cofinite atTop :=
    (Nat.tendsto_div_const_atTop (by decide : 8 ≠ 0)).comp escaping
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp ht).eventually (eventually_ge_atTop (10 * dist w 0)),
    ht.eventually (small_density hν (div_pos he hK))] with b hn hd hs
  let n := radius b / 8
  change 0 < n at hn
  change 10 * dist w 0 ≤ (n:ℝ) at hd
  have hb : 4*(n:ℝ) + 10 * dist w 0 ≤ dist b 0 := by
    rw [← radius_sub b 0,sub_zero]
    have h₈ : 8 * (n:ℝ) ≤ radius b := by exact_mod_cast Nat.mul_div_le (radius b) 8
    linarith
  have hbox : b ∈ box (16*n) := radius_le.mp (by unfold n at *; omega)
  have hpos := twoPoint_pos hν b
  rw [Real.dist_eq,div_sub_one hpos.ne',abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  exact (difference hν hn hb).trans_lt
    ((mul_lt_mul_of_pos_left (hs b hbox) hK).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ hK.ne']))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation
