module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Interface.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Annulus
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Combine the two cutoffs directly on the separated integral.
No large-source comparison is needed at a moving geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open scoped Topology

open Equator.Quiet.Sphere (chord)
open Peak.Curvature (response)
open Cap (outside outside_mem outside_measurable separated)

variable {F : PairField} {D : ℝ → Point 2 → ℝ} {d U T ρ s : ℝ}
    (hp : WeakPair (constantKernel F) D d U) (hr : Reflects F d)

include hp hr

theorem WeakPair.exchange (hT : 0 < T) (hρ : 0 < ρ) {z : Point 2} (hz : z ≠ 0) :
    exchanged F d T ρ z = -d * T * (chordLog ρ 0 z * D T z) := by
  have he : HasDerivAt (fun t => twisted F d T ρ z (0,t)) (-d * T * D T z) 0 := by
    have hq := (((hasDerivAt_id' (0 : ℝ)).const_mul (-d)).exp.const_mul T)
    have hu : HasDerivAt (fun u => constantKernel F u z) (D T z) (T * exp (-d * 0)) := by
      simpa using hp.derivative T hT z hz
    have hi := hu.comp 0
      (show HasDerivAt (fun t => T * exp (-d*t)) (T * -d) 0 by simpa using hq)
    have hv (t : ℝ) : twistSource d T ρ z (0,t) = fun _ => T * exp (-d*t) := by
      funext q
      simp [twistSource]
    rw [show -d * T * D T z = D T z * (T * -d) by ring]
    simpa only [Function.comp_def,twisted,hv,constantKernel] using hi
  rw [exchanged,(tilted_derivative (hr.plane _ hT _ hρ _ hz) (hr.even hT hρ hz) he _).deriv]
  ring

theorem WeakPair.control (hT : 0 < T) (hρ : 0 < ρ) (ε : ℝ) :
    AEStronglyMeasurable (fun z => outside ε z * exchanged F d T ρ z) volume ∧
    ∀ᵐ z ∂volume, ‖outside ε z * exchanged F d T ρ z‖ ≤ ‖-d * T * variation (D T) z‖ := by
  have hx : Measurable (fun z => -d * T * (chordLog ρ 0 z * D T z)) :=
    measurable_const.mul ((chordLog_smooth hρ _).continuous.measurable.mul (hp.measurable _ hT).2)
  refine ⟨((outside_measurable ε).mul hx).aestronglyMeasurable.congr ?_,?_⟩
  · filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
    rw [hp.exchange hr hT hρ hz]
    rfl
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
  rw [norm_mul,Real.norm_of_nonneg (outside_mem ε z).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (outside_mem ε z).2).trans ?_
  rw [hp.exchange hr hT hρ hz,variation,norm_mul (-d * T),norm_mul (-d * T)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul,norm_mul (-log _),norm_neg,Real.norm_eq_abs,
    Real.norm_of_nonneg (log_quadratic_nonneg z)]
  exact mul_le_mul_of_nonneg_right (chordLog_bound hρ z) (norm_nonneg _)

theorem WeakPair.limit (hs : 0 < s) :
    Tendsto (fun p : ℝ × ℝ => separated F d s p.2 p.1)
      ((𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ)))
      (𝓝 (response (sourceIntegral U (constantKernel F)) d s)) := by
  let T := s ^ (-(d / 2))
  have hT : 0 < T := rpow_pos_of_pos hs _
  let l := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[>] (0:ℝ))
  have hρ : Tendsto Prod.snd l (𝓝[>] (0:ℝ)) := tendsto_snd
  have hε : Tendsto Prod.fst l (𝓝[>] (0:ℝ)) := tendsto_fst
  have hpos : ∀ᶠ p in l, 0 < p.2 := hρ.eventually self_mem_nhdsWithin
  rw [hp.response_eq hs]
  refine Tendsto.const_mul _ (tendsto_integral_filter_of_dominated_convergence
    (fun z => ‖-d * T * variation (D T) z‖) ?_ ?_ (((hp.slope hT).1.const_mul _).norm) ?_)
  · exact hpos.mono fun p h => (hp.control hr hT h p.1).1
  · exact hpos.mono fun p h => (hp.control hr hT h p.1).2
  filter_upwards [Measure.ae_ne volume (0 : Point 2)] with z hz
  refine (((chordLog_limit z).comp hρ).mul_const (D T z) |>.const_mul (-d*T)).congr' ?_
  filter_upwards [hpos,hε.eventually (Ioo_mem_nhdsGT (half_pos (Cap.chord_positive hz.symm)))]
    with p h₁ h₂
  have hv : 2 ≤ chord 0 z / p.1 := (le_div_iff₀ h₂.1).mpr (by linarith only [h₂.2])
  rw [outside,smoothTransition.one_of_one_le (by linarith only [hv]),one_mul,
    hp.exchange hr hT h₁ hz]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
