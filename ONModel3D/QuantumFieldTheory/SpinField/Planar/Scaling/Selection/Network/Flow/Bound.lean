module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Chart.Majorant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Analytic.Constructions

/-! Elementary operations on geometric bounds of analytic functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter Chart
open scoped Topology

variable {X V V' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {f : X → V} {o : X} {r s C C' : ℝ}

theorem majorant_shrink (h : Majorant f o r C) (hs : 0 < s) (hr : s ≤ r) : Majorant f o s C := by
  obtain ⟨p,hp,hc⟩ := h
  refine ⟨p,hp.mono (ENNReal.ofReal_pos.mpr hs) (ENNReal.ofReal_le_ofReal hr),fun n => ?_⟩
  refine (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)).trans (hc n)
  exact pow_le_pow_left₀ (by positivity) (by linarith only [hr]) n

theorem majorant_mono (h : Majorant f o r C) (hC : C ≤ C') : Majorant f o r C' :=
  h.imp fun _ hp => ⟨hp.1,fun n => (hp.2 n).trans hC⟩

/-- A bounded linear map preserves a geometric bound. -/
theorem majorant_map (h : Majorant f o r C) (hr : 0 < r) (L : V →L[ℝ] V') :
    Majorant (fun x => L (f x)) o r (‖L‖ * C) := by
  obtain ⟨p,hp,hc⟩ := h
  refine ⟨L.compFormalMultilinearSeries p,L.comp_hasFPowerSeriesOnBall hp,fun n => ?_⟩
  calc
    _ ≤ (‖L‖ * ‖p (n+1)‖) * (2*r)^n :=
      mul_le_mul_of_nonneg_right (L.norm_compContinuousMultilinearMap_le _) (by positivity)
    _ = ‖L‖ * (‖p (n+1)‖ * (2*r)^n) := mul_assoc _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hc n) (norm_nonneg _)

/-- Every analytic function has a geometric bound on some ball. -/
theorem exists_majorant (h : AnalyticAt ℝ f o) : ∃ r > (0:ℝ), ∃ C, Majorant f o r C := by
  obtain ⟨p,R,hp⟩ := h
  obtain ⟨s,hs,hsR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  obtain ⟨C,hC,hc⟩ := p.norm_mul_pow_le_of_lt_radius (hsR.trans_le hp.r_le)
  refine ⟨s/2,by positivity,C/s,p,hp.mono (ENNReal.ofReal_pos.mpr (by positivity)) ?_,
    fun n => ?_⟩
  · refine le_trans ?_ hsR.le
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hs'])
  · rw [le_div_iff₀ hs',mul_div_cancel₀ (s:ℝ) two_ne_zero,mul_assoc,← pow_succ]
    exact hc (n+1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
