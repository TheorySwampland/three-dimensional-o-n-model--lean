module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Integrated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Physical
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Use the explicit strip measure on the variable-temperature family.
The reflected network and its Hilbert space may depend on the law.
No spectral continuity or growth estimate is part of the physical test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum square Decays SmoothWindow axialReading)
open scoped Topology ContDiff

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w v : ℝ → ℝ}
    {q : FieldLaw 2 → ℝ → ℝ} {Z A : FieldLaw 2 → ℝ}

/-- Frequency tests built in a common representation at each law. -/
def Strip (S : LatticeFamily) (w : ℝ → ℝ)
    (q : FieldLaw 2 → ℝ → ℝ) (Z : FieldLaw 2 → ℝ) : Prop :=
  ∀ P ∈ family S, Quiet q Z P →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H),
      Equator.Rigid.Strip.Physical H (axialSpectrum P) w

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)

include hS hg hη hc hC

theorem continuous_square (hv : Decays v) (hP : P ∈ family S) :
    Continuous (square (axialSpectrum P) v) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  obtain ⟨B,hi,hb⟩ := dominate hS hg hη hc hC hv hP (s-1)
  apply continuousAt_of_dominated (F := fun t x => v (t + Real.log x)) _ _ hi
  · exact ae_of_all _ fun x => (hv.continuous.comp (continuous_id.add continuous_const)).continuousAt
  · exact Eventually.of_forall fun t => (integrable hS hg hη hc hC hv hP t).aestronglyMeasurable
  filter_upwards [Ici_mem_nhds (sub_lt_self s one_pos)] with t ht
  exact hb.mono fun _ h => h t ht

theorem smooth (hw : SmoothWindow w) (hP : P ∈ family S) : ContDiff ℝ 2 (logDensity w P) := by
  have hq (v : ℝ → ℝ) (hv : Decays v) : Continuous (Equator.Rigid.quotient w v P) :=
    (continuous_square hS hg hη hc hC hv hP).div (continuous_square hS hg hη hc hC hw.test hP)
      (fun t => ((spectrum hS hg hη hc hC hw hP).square_pos t).ne')
  have h := curvature hS hg hη hc hC hw hP
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,contDiff_succ_iff_deriv,contDiff_one_iff_deriv]
  refine ⟨(density hS hg hη hc hC hw hP).diff,by simp,fun t => (h t).differentiableAt,?_⟩
  rw [show deriv (deriv (logDensity w P)) = fun t =>
    Equator.Rigid.quotient w (deriv (deriv w)) P t - Equator.Rigid.quotient w (deriv w) P t ^ 2
    from funext fun t => (h t).deriv]
  exact (hq _ hw.second).sub ((hq _ hw.first).pow 2)

theorem strip_experiment (hw : SmoothWindow w) (hs : Strip S w q Z) :
    Experiment S Equator.Rigid.Strip.law w q Z := by
  apply experiment hS hg hη hc hC hw Equator.Rigid.Strip.moment
  intro P hP hh
  obtain ⟨H,hH,hI,hK,h⟩ := hs P hP hh
  have hv := spectrum hS hg hη hc hC hw hP
  have hd := density hS hg hη hc hC hw hP
  exact (h.bounds hv hd (smooth hS hg hη hc hC hw hP)).comparison hv hd

theorem strip_reading (hw : SmoothWindow w) (hs : Strip S w q Z)
    (hp : Powers S q Z) (ht : TraceTests S q Z A) :
    AxisReading S q Z (axialReading Equator.Rigid.Strip.law w) A 1 :=
  (strip_experiment hS hg hη hc hC hw hs).axisReading hS hg hη hc hC hp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
