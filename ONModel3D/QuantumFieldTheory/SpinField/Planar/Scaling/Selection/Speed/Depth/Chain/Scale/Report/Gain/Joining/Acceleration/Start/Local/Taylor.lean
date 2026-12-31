module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Majorant
import Mathlib.Analysis.Analytic.Basic

/-! The inward vector and the vacuum reading are expanded together.
This records the actual real Taylor series, including the constant term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local

open Network Network.Flow MeasureTheory
open Letter.Period.Magnetic (N)
open Support (Fiber)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b : ℝ} {X : Finset Site}

open Filter
open scoped Topology NNReal ENNReal

namespace Coefficients

variable {M : ℝ} {s : ℝ≥0} {t : ℝ}

abbrev Values (F : Frame κ) := (Fin F.ends.count → ℝ) × ℝ

def pair (d : Coefficients F M) (j : ℕ) : Values F := (d.arm j,d.vacuum j)

def Taylor (d : Coefficients F M) (f : ℝ → Values F) (s : ℝ≥0) (t : ℝ) : Prop :=
  ∃ p : FormalMultilinearSeries ℝ ℝ (Values F),
    HasFPowerSeriesOnBall f p t s ∧ ∀ j, d.pair j = p.coeff j

theorem of_series (p : FormalMultilinearSeries ℝ ℝ (Values F)) (hM : 1 ≤ M)
    (h : ∀ j, ‖p j‖ ≤ M^(j+1)) :
    ∃ d : Coefficients F M, ∀ j, d.pair j = p.coeff j := by
  have hp (j : ℕ) : ‖p.coeff j‖ ≤ M^(j+1) := by
    refine le_trans ?_ (h j)
    simpa only [FormalMultilinearSeries.coeff,Pi.one_apply,norm_one,Finset.prod_const_one,mul_one]
      using (p j).le_opNorm 1
  refine ⟨⟨fun j => (p.coeff j).1,fun j => (p.coeff j).2,hM,?_,?_⟩,fun j => rfl⟩
  · intro j i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_fst_le _).trans (hp j))
  · intro j
    rw [← Real.norm_eq_abs]
    exact (norm_snd_le _).trans (hp j)

theorem Taylor.hasSum {d : Coefficients F M} {f : ℝ → Values F}
    (h : d.Taylor f s t) {x : ℝ} (hx : ‖x‖ < (s : ℝ)) :
    HasSum (fun j => x^j • d.pair j) (f (t+x)) := by
  obtain ⟨p,hp,hd⟩ := h
  have hs : x ∈ Metric.eball 0 (s : ℝ≥0∞) :=
    mem_eball_zero_iff.mpr (ENNReal.coe_lt_coe.mpr (show ‖x‖₊ < s from hx))
  exact (hp.hasSum hs).congr_fun fun n => by
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,hd]

end Coefficients

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local
end
