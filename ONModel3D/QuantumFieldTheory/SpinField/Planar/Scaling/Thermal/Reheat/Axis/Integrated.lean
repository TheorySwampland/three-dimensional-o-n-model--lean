module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Ceiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Experiment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Past integrability, continuity and regularity of the measured
axis potential follow from one smooth positive frequency window
on the heated family. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (axialSpectrum square line SmoothWindow Density Moment initialMass Comparison)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {w : ℝ → ℝ}
    (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hC : 0 < C) (hw : SmoothWindow w)

include hS hg hη hc hC hw

theorem continuous_scale (s : ℝ) :
    ContinuousOn (fun P => square (axialSpectrum P) w s) (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  have hv : ContinuousOn (fun P => profile P (Real.exp s)) (family S) := by
    rw [continuousOn_iff_continuous_domRestrict,continuous_iff_seqContinuous]
    intro u x hu
    exact hg.moving_profile hη hc hS (fun i => (u i).property)
      (tendsto_subtype_rng.mp hu) (Real.exp_pos s) (fun _ => Real.exp_pos _) tendsto_const_nhds
  have ht := (initial hS hg hη hc hC hw.test).comp
    (hg.continuousOn_action hη hc hC hS s) (fun _ hP => hg.action_mem hη hc hC hS hP s)
  refine (hv.mul ht).congr fun _ hP => ?_
  simpa only [zero_add] using! square_action hS hg hη hc hC hP hw.test.continuous s 0

theorem past_bound (u : ℝ) :
    ∃ L : ℝ, ∀ P ∈ family S, ∀ s ∈ Iic u,
      ‖Real.exp (logDensity w P s)‖ ≤ L * Real.exp s := by
  obtain ⟨A,hA⟩ := (hg.compact_family hη hc hS).bddAbove_image (initial hS hg hη hc hC hw.test)
  obtain ⟨B,hb,hB⟩ := envelope hS hg hη hc hC
  refine ⟨2*|A| * (B * (1 + Real.exp u ^ 2)),fun P hP s hs => ?_⟩
  have he := Real.exp_pos s
  have hp := (spectrum hS hg hη hc hC hw hP).square_pos s
  have hh := (hB P hP _ he).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ he.le (Real.exp_le_exp.mpr hs) 2)) hb)
  have hl : square (axialSpectrum P) w s ≤ 2*|A| * line P (Real.exp s) := by
    have hy : square (axialSpectrum (action s P)) w 0 ≤ A :=
      hA (mem_image_of_mem _ (hg.action_mem hη hc hC hS hP s))
    have ht := square_action hS hg hη hc hC hP hw.test.continuous s 0
    rw [zero_add] at ht
    exact ht.trans_le ((mul_le_mul_of_nonneg_left (hy.trans (le_abs_self _))
      (positive hS hg hη hc hC hP s).le).trans_eq (by rw [component P he]; ring))
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,logDensity,Equator.Rigid.profile,Real.exp_add,
    Real.exp_log hp,show Real.exp (3*s) = Real.exp s ^ 3 by simpa using Real.exp_natCast_mul 3 s]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*|A|)) he.le)

theorem density (hP : P ∈ family S) : Density (logDensity w P) := by
  obtain ⟨A,B,ha,hb,hh⟩ := regularity hS hg hη hc hC hw
  have hd : Differentiable ℝ (logDensity w P) :=
    fun t => (derivative hS hg hη hc hC hw hP t).differentiableAt
  refine ⟨hd,?_,upper hS hg hη hc hC hP (spectrum hS hg hη hc hC hw hP) hd,
    ⟨A,ha,(hh P hP).1⟩,B,hb,(hh P hP).2⟩
  intro u
  obtain ⟨L,hh'⟩ := past_bound hS hg hη hc hC hw u
  exact ((integrableOn_exp_Iic u).const_mul L).mono' hd.continuous.rexp.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Iic).mono fun _ hs => hh' P hP _ hs)

theorem continuous_mass : ContinuousOn (initialMass w) (family S) := by
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  obtain ⟨L,hh⟩ := past_bound hS hg hη hc hC hw 0
  rw [continuousOn_iff_continuous_domRestrict]
  have ht : Continuous (fun Y : family S => ∫ t in Iic (0:ℝ), Real.exp (logDensity w Y.val t)) := by
    refine continuous_of_dominated (F := fun Y : family S => fun t => Real.exp (logDensity w Y.val t))
      (fun Y => ((density hS hg hη hc hC hw Y.property).past 0).aestronglyMeasurable)
      (fun Y => (ae_restrict_mem measurableSet_Iic).mono fun _ ht => hh _ Y.property _ ht)
      ((integrableOn_exp_Iic 0).const_mul L) ?_
    refine ae_of_all _ fun t => ?_
    have hs := continuousOn_iff_continuous_domRestrict.mp (continuous_scale hS hg hη hc hC hw t)
    exact (continuous_const.add (hs.log fun Y =>
      ((spectrum hS hg hη hc hC hw Y.property).square_pos t).ne')).rexp
  exact ht.congr fun _ => (zero_add _).symm

theorem experiment {ρ : Measure ℝ} {q : FieldLaw 2 → ℝ → ℝ} {Z : FieldLaw 2 → ℝ}
    (hm : Moment ρ) (ha : ∀ P ∈ family S, Quiet q Z P → Comparison ρ (axialSpectrum P) w) :
    Experiment S ρ w q Z :=
  ⟨hm,fun _ => spectrum hS hg hη hc hC hw,fun _ => density hS hg hη hc hC hw,
    continuous_mass hS hg hη hc hC hw,ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
