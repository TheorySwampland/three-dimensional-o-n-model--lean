module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Prediction.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Estimate.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Clip the actual joint energy before conditioning. Only one extra
moment beyond the desired order is needed for the clipping loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open Filter Finset MeasureTheory
open Shield Shield.Frontier
open Stress.Fixed.Gap.Report (Test)
open scoped Classical

variable {Ω X A T Y : Type} [MeasurableSpace Ω] {μ ν : Measure Ω} {a : Ω → A}
    {g f : Ω → ℝ} {M E δ : ℝ}

open Network.Eliminate.Origin.Point.Trim (clip)
open Reflect.Trial (clip_nearest clip_test)

variable {k : ℕ} {N C D H : ℝ}

private theorem point (hM : 0 < M) (x : ℝ) (k : ℕ) :
    |x - clip M x| ≤ |x|^(k+1)/M^k := by
  rcases le_total |x| M with hx|hx
  · rw [clip,min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1,sub_self,abs_zero]
    positivity
  apply (le_div_iff₀ (by positivity : 0 < M^k)).mpr
  have hh : |x - clip M x| ≤ |x| := by
    simpa only [sub_zero] using clip_nearest (show |(0:ℝ)| ≤ M by simpa using hM.le) x
  exact (mul_le_mul hh (pow_le_pow_left₀ hM.le hx k) (by positivity) (abs_nonneg _)).trans_eq
    (pow_succ' |x| k).symm

variable [IsFiniteMeasure μ]

theorem clipped (hM : 0 < M) (hf : Test f C) (hm : (∫ ω, |f ω|^(k+1) ∂μ) ≤ H) :
    (∫ ω, |f ω - clip M (f ω)| ∂μ) ≤ H / M^k := by
  have hb : Test (fun ω => |f ω|^(k+1)) (C^(k+1)) := by
    refine ⟨hf.1.abs.pow_const _,fun ω => ?_⟩
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hf.2 ω) _
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    ((hb.integrable μ).div_const (M^k)) (.of_forall fun _ => point hM _ k)).trans ?_
  rw [integral_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

theorem clipped_distance (hM : 0 < M) (hN : M ≤ N) (hf : Test f C) (hg : Test g D)
    (hf' : (∫ ω, |f ω|^(k+1) ∂μ) ≤ H) (hg' : (∫ ω, |g ω|^(k+1) ∂μ) ≤ H)
    (hd : (∫ ω, |g ω - f ω| ∂μ) ≤ E) (hH : 0 ≤ H) :
    (∫ ω, |clip N (g ω) - clip M (f ω)| ∂μ) ≤ E + 2*(H/M^k) := by
  have hn := hM.trans_le hN
  have hu : Integrable (fun ω => |g ω - f ω|) μ := ((hg.integrable μ).sub (hf.integrable μ)).abs
  have hv : Integrable (fun ω => |f ω - clip M (f ω)|) μ := ((hf.integrable μ).sub ((clip_test hM.le hf.1).integrable μ)).abs
  have hw : Integrable (fun ω => |g ω - clip N (g ω)|) μ := ((hg.integrable μ).sub ((clip_test hn.le hg.1).integrable μ)).abs
  have huv : Integrable (fun ω => |g ω - f ω| + |f ω - clip M (f ω)|) μ := hu.add hv
  refine le_trans (b := ∫ ω, |g ω - f ω| + |f ω - clip M (f ω)| + |g ω - clip N (g ω)| ∂μ)
    (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) ((hu.add hv).add hw) ?_) ?_
  · refine .of_forall fun ω => ?_
    dsimp only
    rw [add_comm (_ + _) _,abs_sub_comm (g ω) (clip N _)]
    exact (abs_sub_le _ (g ω) _).trans (add_le_add le_rfl (abs_sub_le _ (f ω) _))
  rw [integral_add huv hw,integral_add hu hv]
  have hh := (clipped hn hg hg').trans
    (div_le_div_of_nonneg_left hH (by positivity) (pow_le_pow_left₀ hM.le hN k))
  linarith only [clipped hM hf hf',hh,hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
