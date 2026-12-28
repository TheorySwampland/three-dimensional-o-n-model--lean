module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Coefficient
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-! Power series on an arc, with coefficients in a real normed space.
The derivative multiplied by the parameter acts diagonally. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter FormalMultilinearSeries
open scoped Topology

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
    {f g : ℝ → E} {u v : ℕ → E}

def Expands (f : ℝ → E) (u : ℕ → E) : Prop :=
  ∀ᶠ t : ℝ in 𝓝 0, HasSum (fun k => t ^ k • u k) (f t)

private def sequence (u : ℕ → E) : FormalMultilinearSeries ℝ ℝ E :=
  fun k => ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (u k)

private theorem sequence_coeff (u : ℕ → E) (k : ℕ) : (sequence u).coeff k = u k := by
  simp [sequence, FormalMultilinearSeries.coeff]

private theorem Expands.series (h : Expands f u) : HasFPowerSeriesAt f (sequence u) 0 := by
  rw [hasFPowerSeriesAt_iff]
  simpa only [Expands, sequence_coeff, zero_add] using h

theorem expands_of_analytic (h : AnalyticAt ℝ f 0) : ∃ u, Expands f u := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.coeff, by simpa only [Expands, zero_add] using hasFPowerSeriesAt_iff.mp hp⟩

theorem Expands.unique (hu : Expands f u) (hv : Expands g v) (he : f =ᶠ[𝓝 0] g) : u = v := by
  have ht := hu.series.eq_formalMultilinearSeries_of_eventually hv.series he
  funext k
  simpa only [sequence_coeff] using congrArg (fun p => coeff p k) ht

theorem Expands.absolute (h : Expands f u) :
    ∀ᶠ t : ℝ in 𝓝 0, Summable fun k => ‖t ^ k • u k‖ := by
  obtain ⟨r, hr⟩ := h.series
  filter_upwards [Metric.eball_mem_nhds (0 : ℝ) (hr.r_pos.trans_le hr.r_le)] with t ht
  simpa only [apply_eq_pow_smul_coeff, sequence_coeff] using
    (sequence u).summable_norm_apply ht

theorem Expands.sub (hu : Expands f u) (hv : Expands g v) :
    Expands (fun t => f t - g t) (fun k => u k - v k) := by
  filter_upwards [hu, hv] with t ht ht'
  simpa only [smul_sub] using ht.sub ht'

theorem Expands.map (hu : Expands f u) (P : E →L[ℝ] T) : Expands (P ∘ f) (P ∘ u) := by
  filter_upwards [hu] with t ht
  simpa only [Function.comp_apply, map_smul] using P.hasSum ht

theorem Expands.euler_deriv [CompleteSpace E] (hu : Expands f u) :
    Expands (fun t => t • deriv f t) (euler u) := by
  obtain ⟨r, hr⟩ := hu.series
  filter_upwards [hasFPowerSeriesAt_iff.mp hr.fderiv.hasFPowerSeriesAt] with t ht
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.range_one, Finset.sum_singleton, euler_zero, smul_zero, sub_zero]
  have hd := ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).hasSum ht).const_smul t
  simpa only [zero_add, ContinuousLinearMap.apply_apply, _root_.smul_apply,
    derivSeries_coeff_one, sequence_coeff, fderiv_apply_one_eq_deriv, euler,
    pow_succ', mul_smul] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
