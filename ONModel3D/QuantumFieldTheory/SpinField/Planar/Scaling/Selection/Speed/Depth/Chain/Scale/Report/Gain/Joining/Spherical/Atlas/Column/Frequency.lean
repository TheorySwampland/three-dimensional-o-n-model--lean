module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Observation.Readout
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The normalized sine expansion is bounded coefficientwise
down to zero frequency. Its constant limit reads exactly one leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Letter.Period.Magnetic.Initial
open MeasureTheory Filter
open scoped Topology Classical

namespace Column

def multiplier (e : ℝ) (k : ℕ) := phase (-Complex.I) k * e^(k-1)

theorem multiplier_bound {e : ℝ} (he : e ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    |multiplier e k| ≤ 1 := by
  rw [multiplier,abs_mul,abs_of_nonneg (pow_nonneg he.1 _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ he.1 he.2)).trans
    (phase_le (by simp) _)

theorem multiplier_first (k : ℕ) : multiplier 0 k = if k = 1 then 1 else 0 := by
  match k with
  | 0 => simp [multiplier,phase]
  | 1 => simp [multiplier,phase]
  | n+2 => simp [multiplier]

theorem linear_limit {f : ℕ → ℝ} {y : ℝ → ℝ}
    (hy : ∀ e ∈ Set.Icc (0:ℝ) 1, HasSum (fun k => multiplier e k * f k) (y e)) :
    Tendsto y (𝓝[>] 0) (𝓝 (f 1)) := by
  let a := fun (e : ℝ) k => multiplier e k * f k
  have h (k : ℕ) : Tendsto (fun e => a e k) (𝓝[>] 0) (𝓝 (a 0 k)) :=
    (show Continuous (fun e => a e k) by unfold a multiplier; fun_prop).continuousWithinAt
  have hm : ∀ᶠ e in 𝓝[>] (0:ℝ), e ∈ Set.Icc (0:ℝ) 1 :=
    by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (show (0:ℝ) < 1 from zero_lt_one))] with e he he'
      exact ⟨le_of_lt he,le_of_lt he'⟩
  have hu := (hy 1 ⟨zero_le_one,le_rfl⟩).summable.norm
  have ht := tendsto_tsum_of_dominated_convergence (f := a) (g := a 0) hu h
    (hm.mono fun e he k => by
      simp only [a,multiplier,norm_mul,one_pow,mul_one]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _)
        (by rw [Real.norm_of_nonneg (pow_nonneg he.1 _)]; exact pow_le_one₀ he.1 he.2))
        (norm_nonneg _))
  have he : ∑' k, a 0 k = f 1 := by simp [a,multiplier_first,ite_mul]
  rw [he] at ht
  exact ht.congr' (hm.mono fun e he => (hy e he).tsum_eq)

theorem sine_moment {μ : FieldLaw 2} {Z : Field 2 → ℝ} {f : SpinTest 2}
    (hm : FirstZero.RegularLaw μ) (hZ : MemLp Z 2 μ.toMeasure)
    (hf : HasCompactSupport ⇑f) {e : ℝ} (he : 0 < e) :
    HasSum (fun k : ℕ => multiplier e k / k.factorial * ∫ ω, (ω f)^k * Z ω ∂μ.toMeasure)
      (∫ ω, Reference.Observation.sine e (ω f) * Z ω ∂μ.toMeasure) := by
  have hp : HasCompactSupport ⇑(e • f) := hf.comp_left (g := fun x => e • x) (smul_zero _)
  have h := (wave_moment hm hZ hp (a := -Complex.I) (by simp)).mul_left e⁻¹
  have hs (ω : Field 2) : wave (-Complex.I) (ω (e • f)) = Real.sin (e * ω f) := by
    rw [map_smul,smul_eq_mul,wave,mul_comm Complex.I,Complex.exp_mul_I]
    rw [← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp [-Complex.ofReal_sin,-Complex.ofReal_cos,Complex.mul_re]
  have hi (ω : Field 2) : Reference.Observation.sine e (ω f) * Z ω =
      e⁻¹ * (wave (-Complex.I) (ω (e • f)) * Z ω) := by
    rw [hs,Reference.Observation.sine_eq he.ne',div_eq_inv_mul,mul_assoc]
  simp_rw [hi]
  rw [integral_const_mul]
  refine h.congr_fun fun k => ?_
  simp_rw [map_smul,smul_eq_mul,mul_pow,mul_assoc,integral_const_mul]
  cases k with
  | zero => simp [multiplier,phase]
  | succ k =>
    rw [multiplier,Nat.succ_sub_one,pow_succ]
    field_simp

end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
