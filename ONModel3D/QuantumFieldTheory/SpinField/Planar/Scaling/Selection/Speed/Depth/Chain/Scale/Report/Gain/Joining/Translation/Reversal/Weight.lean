module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Series
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! Recover a power of the parameter without any coefficient loss. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {k i d e l n : ℕ} {E A B C R : ℝ} {x y z w : ℂ}
    {f g f' g' : ℂ → ℂ}

theorem Series.shift (h : Series k e E A R f g) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hd : d ≤ e) : Series k d E A R ((fun z : ℂ => z^(e-d))*f) ((fun z : ℂ => z^(e-d))*g) := by
  have hp : AnalyticAt ℂ (fun z : ℂ => z^(e-d)) 0 := analyticAt_id.pow _
  refine ⟨h.nonneg,hp.mul h.first,hp.mul h.second,fun i hi => ?_⟩
  rw [coeff_mul hp h.first,coeff_mul hp h.second]
  simp only [Attach.power_coeff,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_range,Nat.lt_succ_iff]
  split
  · rw [show d+i = e+(i-(e-d)) by omega]
    exact h.bound _ (by omega)
  have ha := h.nonneg
  exact Pair.zero he (by positivity)

theorem Series.promote (h : Series k d E A R f g) (he : 0 ≤ E) (hr : 0 ≤ R)
    (hc : 1 ≤ C) (hd : 0 < d) (hb : 0 ≤ B) (ha : A ≤ B*C) :
    Series k d E B (R*C) f g := by
  refine ⟨hb,h.first,h.second,fun i hi => (h.bound i hi).mono he ?_⟩
  rw [mul_pow,mul_comm (R^(d+i)) (C^(d+i)),← mul_assoc]
  calc
    _ ≤ B*C*R^(d+i) := mul_le_mul_of_nonneg_right ha (by positivity)
    _ ≤ _ := by
      gcongr
      exact le_self_pow₀ hc (by omega)

theorem coeff_eq {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (i : ℕ) :
    coeff f i = coeff g i := by
  rw [coeff,coeff,(h.iteratedDeriv i).eq_of_nhds]

theorem Series.congr (h : Series k d E A R f g) (hf : f =ᶠ[𝓝 0] f') (hg : g =ᶠ[𝓝 0] g') :
    Series k d E A R f' g' := by
  refine ⟨h.nonneg,h.first.congr hf,h.second.congr hg,fun i hi => ?_⟩
  rw [← coeff_eq hf,← coeff_eq hg]
  exact h.bound i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
