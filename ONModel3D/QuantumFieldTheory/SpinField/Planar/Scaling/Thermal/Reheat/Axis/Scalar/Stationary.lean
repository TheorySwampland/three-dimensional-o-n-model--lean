module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Invariant
public import Mathlib.Analysis.Calculus.Deriv.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Motion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import UniqueCFT.Analysis.Multiplicative

/-! Stationarity of the axial readings gives a multiplicative positive
profile on logarithmic radii. The thermal strict bounds locate its exponent. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar

open Critical Filter
open scoped Topology

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}

theorem stationary (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η)
    (hc : 0 < c) (hC : 0 < C) (hQ : Q ∈ family S)
    (hd : ∀ (r : ℝ), 0 < r → ∀ t : ℝ, HasDerivAt (fun s => profile (action s Q) r) 0 t) :
    1/2 < axisDimension Q ∧ axisDimension Q < 3/4 ∧
      (∀ r > (0 : ℝ), profile Q r = r ^ (-2 * axisDimension Q)) := by
  have hconst (r : ℝ) (hr : 0 < r) (t : ℝ) : profile (action t Q) r = profile Q r := by
    have he := is_const_of_deriv_eq_zero (f := fun s => profile (action s Q) r)
      (fun s => (hd r hr s).differentiableAt) (fun s => (hd r hr s).deriv) t 0
    rw [hg.action_zero hη hc hS hQ] at he
    exact he
  have ho := hg.orbit hη hc hC hS hQ
  have hpos (t : ℝ) := ho.strict.positive _ (Real.exp_pos t)
  have hw : Continuous (fun t => profile Q (Real.exp t)) := by
    refine continuous_iff_seqContinuous.mpr fun u t ht => ?_
    exact hg.moving_profile hη hc hS (Y := fun _ => Q) (fun _ => hQ) tendsto_const_nhds
      (Real.exp_pos t) (fun _ => Real.exp_pos _) ((Real.continuous_exp.tendsto t).comp ht)
  obtain ⟨_, _, _, h⟩ := hQ
  have hm (s t : ℝ) : profile Q (Real.exp (s+t)) =
      profile Q (Real.exp s) * profile Q (Real.exp t) := by
    have he := h.profile_zoom hS hg hη hc (Real.exp_pos t) (hpos t) (Real.exp_pos s)
    change profile (action t Q) (Real.exp s) = _ at he
    rw [hconst _ (Real.exp_pos s)] at he
    rw [Real.exp_add]
    exact ((eq_div_iff (hpos t).ne').mp he).symm
  obtain ⟨d, he⟩ := UniqueCFT.exists_exp_of_measurable_mul _ hw.measurable hpos hm
  have hd' : -2 * axisDimension Q = d := by
    rw [axisDimension, he 1, Real.log_exp]
    ring
  have hpow (r : ℝ) (hr : 0 < r) : profile Q r = r ^ (-2 * axisDimension Q) := by
    rw [hd', Real.rpow_def_of_pos hr, ← he, Real.exp_log hr]
  obtain ⟨hlo, hhi⟩ := ho.strict.dimension hpow
  exact ⟨hlo, hhi, hpow⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar
