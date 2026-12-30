module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle.Event
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Cylinder indicators on the Haar square are total. Each such
indicator is obtained by applying one matrix unit to the constant
vector, independently of the input column of the unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open Equator.Plane (Bit place)
open Equator.Plane.Bridge (area Row hit)
open Stiffness.Markov (level upper lower mirror reindex)
open Planar.Recovery.Plane.Sheet.Mirror (Gate)
open Thermal.Exclusion.Detection.Positive (square)
open Positive.Rank (bottom coord)
open scoped InnerProductSpace

variable {h : ℕ} {s t : Finset Bit} {x y : Row s}

open Positive.Rank (Patch)
open Thermal.Exclusion.Detection.Positive (prior)
open Planar.Recovery.Plane.Sheet.Mirror (gate)
open FixedCenter.Large.Projection (lift inner_lift)
open scoped Classical

def flat (h : ℕ) : Positive.Square.Space h := lift 1

theorem flat_ae (h : ℕ) : ⇑(flat h) =ᵐ[prior (Patch h)] fun _ => (1 : ℝ) :=
  ContinuousMap.coeFn_toLp _ _

theorem flat_inner (h : ℕ) : ⟪flat h,flat h⟫_ℝ = 1 := by
  rw [flat,inner_lift]
  simp

def flag (hs : Within h s) (x : Row s) : Positive.Square.Space h :=
  indicatorConstLp 2 (cell_measurable hs x) (measure_ne_top _ _) (1:ℝ)

theorem flag_ae (hs : Within h s) (x : Row s) :
    ⇑(flag hs x) =ᵐ[prior (Patch h)] (cell hs x).indicator (fun _ => (1 : ℝ)) :=
  indicatorConstLp_coeFn (hs := cell_measurable hs x) (hμs := measure_ne_top _ _)

theorem entry_flat {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    (hh : 1 ≤ h) (hs : Within h s) (x y : Row s) : entry hν hh x y (flat h) = flag hs x := by
  apply Lp.ext
  exact (entry_lift hν hh hs (gate x y) 1).2.trans (flag_ae hs x).symm

theorem sum_flag (hs : Within h s) : ∑ x : Row s, flag hs x = flat h := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (flag hs),ae_all_iff.mpr (flag_ae hs),
    flat_ae h] with w hw hv hf
  let y : Row s := fun i => Equator.Plane.digit i.val.2 (w (address hs i))
  rw [hw,hf,Finset.sum_eq_single y]
  · rw [hv,Set.indicator_of_mem (show w ∈ cell hs y from fun _ => rfl)]
  · intro z _ hz
    rw [hv,Set.indicator_of_notMem (show w ∉ cell hs z from fun he => hz (funext he).symm)]
  simp

theorem flag_total (u : Positive.Square.Space h)
    (hu : ∀ (s : Finset Bit) (hs : Within h s) (x : Row s), ⟪flag hs x,u⟫_ℝ = 0) :
    u = 0 := by
  have hi : Integrable (⇑u) (prior (Patch h)) := (Lp.memLp u).integrable one_le_two
  have hc {s : Finset Bit} (hs : Within h s) (x : Row s) :
      ∫ w in cell hs x, u w ∂prior (Patch h) = 0 := by
    simpa only [flag,L2.inner_indicatorConstLp_one] using hu s hs x
  have he : Within h ∅ := by intro i hi; simp [area] at hi
  have h₀ : ∫ w, u w ∂prior (Patch h) = 0 := by
    let z : Row ∅ := fun _ => false
    have h₁ : cell he z = Set.univ := Set.eq_univ_of_forall fun _ i =>
      (Finset.notMem_empty _ i.property).elim
    simpa only [h₁,setIntegral_univ] using hc he z
  apply Lp.ext
  refine (hi.ae_eq_zero_of_forall_setIntegral_eq_zero ?_).trans (Lp.coeFn_zero _ _ _).symm
  intro E hm _
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ => ∫ w in S, u w ∂prior (Patch h) = 0)
    (events_generate h) (events_pi h) setIntegral_empty ?_ ?_ ?_ E hm
  · rintro _ ⟨s,hs,x,rfl⟩
    exact hc hs x
  · intro S hS h'
    simpa only [h',zero_add,h₀] using integral_add_compl hS hi
  intro f hd hf h'
  rw [integral_iUnion hf hd hi.integrableOn]
  simp [h']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Angle
end
