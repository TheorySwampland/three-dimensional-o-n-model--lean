module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Rescale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! The actual heated kernel has the critical short-distance limit.
Use a fixed short physical ratio before passing to the lattice limit,
then let the ratio tend to zero. Neither vanishing scaled mass nor
identification of two positive-dose limits is an input. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Dose (OneArm Forest)
open QFTInfra.Foundation (Point)
open Reheat (kernel row)
open Stress (position)
open Equator.Rigid (factor)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {u v : ℕ → ℕ} {P Q : FieldLaw 2} {t Δ e : ℝ} {X : Point 2}

theorem original (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hv : Tendsto v atTop atTop) (hvp : ∀ i, 0 < v i)
    (hc : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S p)
      (reciprocal (v i) (hvp i))) Q) (hX : X ≠ 0) :
    Tendsto (fun i => factor ν S p (v i) (hvp i) *
      twoPoint ν (Collision.cell (reciprocal (v i) (hvp i)) X)) atTop (𝓝 (kernel Q X)) := by
  let a (i) := reciprocal (v i) (hvp i)
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hv)
  have hh : HasFieldLimit atTop (fun i => law (XY.freeState betaChi) S (probeUnit ν S p) (a i)) Q := by
    rw [← free_unique hν NonGaussian.Threshold.free_at_chi]
    exact hc
  have hx : Tendsto (fun i => position (a i) (Collision.cell (a i) X)) atTop (𝓝 X) :=
    (Collision.tendsto_rounded X).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing ha)
  have ht := Reheat.tendsto_kernel (β := fun _ => betaChi) hν hS hp ha
    (Eventually.of_forall fun _ => ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩) hh hX hx
  rw [← free_unique hν NonGaussian.Threshold.free_at_chi] at ht
  exact ht

theorem interior (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ha : OneArm ν) (hf : ∀ᶠ M in atTop, Forest ν (Unit.T ν) M)
    (ht : 0 ≤ t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hX : X ≠ 0) (hn : ‖X‖ < 1) :
    Tendsto (fun r : ℝ => r^(2*Δ) * kernel P (r • X)) (𝓝[>] 0) (𝓝 (kernel Q X)) := by
  have hT := hb.tendsto_T hν hp
  have he : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith only [hh]
  have hz : Tendsto (fun r : ℝ => t * r^(3-e)) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow he.ne',mul_zero] using (hi.rpow_const (p := 3-e) (.inr he.le)).const_mul t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := uniform hν hS hp hT ha hf hX hn (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,hz.eventually_lt_const hδ] with r hr hr'
  change 0 < r at hr
  obtain ⟨v,hvp,hv,hvu⟩ := Heat.rescaled_integer h.strict.tendsto_atTop hr
  obtain ⟨hc,hb',_,hT'⟩ := hb.moving_units hν hp h.strict h.critical hd hr hvp hvu
  let a (i) := reciprocal (v i) (hvp i)
  have hv' : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hv)
  have hx : Tendsto (fun i => position (a i) (Collision.cell (a i) X)) atTop (𝓝 X) :=
    (Collision.tendsto_rounded X).comp (NonGaussian.Ratio.tendsto_atBot_of_vanishing hv')
  have h₁ := original hν hS hp hv hvp hc hX
  have h₂ := Heat.rescaled_kernel hν hS hp h hT ht hr hvu hvp hb' hX hx
  rw [dist_comm,Real.dist_eq]
  refine lt_of_le_of_lt (le_of_tendsto (h₁.sub h₂).abs ?_) (half_lt_self hε)
  filter_upwards [hv.eventually hu,(hT'.const_mul t).eventually_le_const hr'] with i hi hi'
  have hp₁ := Unit.T_pos hν (h.pos i)
  have hp₂ := Unit.T_pos hν (hvp i)
  let s := t * (Unit.T ν (v i) / Unit.T ν (u i))
  have hs : s ∈ Set.Icc (0:ℝ) δ := ⟨mul_nonneg ht (div_pos hp₂ hp₁).le,hi'⟩
  have hw := hi (hvp i) s hs
  have hrw : row (Unit.T ν) s (v i) = row (Unit.T ν) t (u i) := by
    unfold row temperature s
    rw [← mul_div_assoc,div_right_comm,mul_div_cancel_right₀ _ hp₂.ne']
  dsimp only at hw
  rw [hrw,mul_sub] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Calibration
