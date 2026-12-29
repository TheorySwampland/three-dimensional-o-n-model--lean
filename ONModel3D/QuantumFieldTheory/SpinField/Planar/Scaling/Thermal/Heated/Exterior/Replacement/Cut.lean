module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Replacement.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Heat
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer a bounded residual from the infinite-volume field to
the free cube before restoring the tail of the projected bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress.Fixed
open scoped Topology

variable {ν : Bond.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u v : ℕ → ℕ} {hu : ∀ i, 0 < u i} {hv : ∀ i, 0 < v i} {Q : FieldLaw 2}

open Stress.Fixed.Construction
open NonGaussian (betaChi)
open scoped BoundedContinuousFunction

variable {a T ε : ℝ} {F : Bond.Test}

def trim (T x : ℝ) := max (-T) (min T x)

theorem trim_abs (hT : 0 < T) (x : ℝ) : |trim T x| ≤ T :=
  abs_le.mpr ⟨le_max_left _ _,max_le (neg_le_self hT.le) (min_le_left _ _)⟩

theorem trim_error (hT : 0 < T) (x : ℝ) :
    |x - trim T x| = max (|x| - T) 0 := by
  rw [trim]
  rcases le_total T x with h|h
  · rw [min_eq_left h,max_eq_right (neg_le_self hT.le),
      abs_of_pos (hT.trans_le h),abs_of_nonneg (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]
  rw [min_eq_right h]
  rcases le_total (-T) x with h'|h'
  · rw [max_eq_right h',sub_self,abs_zero,max_eq_right
      (sub_nonpos.mpr (abs_le.mpr ⟨h',h⟩))]
  rw [max_eq_left h',abs_of_nonpos (h'.trans (neg_nonpos.mpr hT.le)),
    abs_of_nonpos (sub_nonpos.mpr h'),max_eq_left (by linarith)]
  ring

theorem trim_dist (T x y : ℝ) : |trim T x - trim T y| ≤ |x-y| := by
  unfold trim
  rw [max_comm (-T),max_comm (-T)]
  apply (abs_max_sub_max_le_abs ..).trans
  simpa only [sub_self,abs_zero,max_eq_right (abs_nonneg (x-y))] using abs_min_sub_min_le_max T x T y

def clipAnnular (hT : 0 < T) (F : Bond.Test) : Bond.Test :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun ω => trim T (F ω))
    (continuous_const.max (continuous_const.min F.continuous)) T
    (fun _ => (Real.norm_eq_abs _).trans_le (trim_abs hT _))

theorem truncate_annular (hF : Bond.Annular a F) (hT : 0 < T) :
    Bond.Annular a (clipAnnular hT F) :=
  fun σ τ hs => congrArg (trim T) (hF σ τ hs)

theorem reverse_small (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hT : 0 < T) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ X : Observable, Measurable X →
      DependsOn X (box n : Set Site) → (∀ σ, |X σ| ≤ T) →
      (∫ σ, |X σ| ∂ν.toMeasure) ≤ δ →
      (∫ σ, |X σ| ∂(freeCube n).toMeasure) ≤ ε := by
  obtain ⟨γ,c,C,hγ,_,hc,_,hr⟩ := reverseMoment_of_twist hν ht
  have hdec := (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((tendsto_rpow_atTop hγ).const_mul_atTop hc))).const_mul (T*C)
  rw [mul_zero] at hdec
  obtain ⟨H,hH,hH'⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (hdec.eventually_lt_const hε)).exists
  refine ⟨T * Real.exp (-H),by positivity,?_⟩
  filter_upwards [hr] with n hn X hm hd hb hx
  let Y := fun σ => |X σ| / T
  have hY : Measurable Y := hm.abs.div_const _
  have hs : DependsOn Y (box n : Set Site) :=
    fun _ _ he => congrArg (fun z => |z| / T) (hd he)
  have hi (σ) : Y σ ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (abs_nonneg _) hT.le,(div_le_one hT).mpr (hb σ)⟩
  have hu : (∫ σ, Y σ ∂ν.toMeasure) ≤ Real.exp (-H) := by
    unfold Y
    rw [integral_div,div_le_iff₀' hT]
    exact hx
  have hv := hn Y hY hs hi H hH hu
  unfold Y at hv
  rw [integral_div,div_le_iff₀' hT,← mul_assoc] at hv
  exact hv.trans hH'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
end
