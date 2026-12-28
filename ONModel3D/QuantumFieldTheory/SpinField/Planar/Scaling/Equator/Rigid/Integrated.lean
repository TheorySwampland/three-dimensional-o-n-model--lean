module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Ceiling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Law
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Integrate the scaled norm from the infinite past. The common
majorant follows by comparing the initial window norm with the
two-point value at unit distance on the compact space of laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.SmoothWindow

open Critical Collision Filter MeasureTheory NonGaussian Set Orbit
open Selection.Speed (spacing)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {η : ℝ} {w : ℝ → ℝ}
    (hw : SmoothWindow w) (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0)

include hw hg hν hS hp

theorem continuous_scale (s : ℝ) :
    ContinuousOn (fun P => square (axialSpectrum P) w s) (clusterLaws ν S p) := by
  have hc := (hw.test.continuous_initial hg hν hS hp).comp
    (continuousOn_timeAct hν hS hp s) (fun _ hP => timeAct_mem hν hS hp hP s)
  exact (((continuousOn_gain hν hS hp (spacing s)).pow 2).mul hc).congr fun _ hP =>
    hw.test.transport hg hν hS hp hP s

theorem line_bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ P ∈ clusterLaws ν S p, ∀ s : ℝ,
      square (axialSpectrum P) w s ≤ A * line P (Real.exp s) := by
  have hc := (hw.test.continuous_initial hg hν hS hp).div
    (continuousOn_line hν hS hp one_pos) (fun _ hP => (hg.unit hν hS hp hP).ne')
  obtain ⟨B, hb⟩ := (clusterLaws_compact hν hS hp).bddAbove_image hc
  refine ⟨|B|, abs_nonneg _, fun P hP s => ?_⟩
  have hm := timeAct_mem hν hS hp hP s
  have he : square (axialSpectrum (timeAct p s P)) w 0 / line (timeAct p s P) 1 ≤ B :=
    hb (mem_image_of_mem _ hm)
  have hi := (div_le_iff₀ (hg.unit hν hS hp hm)).mp (he.trans (le_abs_self _))
  have hu := line_timeAct hν hS hp hP s one_pos
  rw [mul_one] at hu
  rw [hw.test.transport hg hν hS hp hP s, hu, mul_left_comm |B|]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

theorem past_bound (u : ℝ) :
    ∃ C : ℝ, ∀ P ∈ clusterLaws ν S p, ∀ s ∈ Iic u,
      ‖Real.exp (profile (axialSpectrum P) w s)‖ ≤ C * Real.exp s := by
  obtain ⟨A, ha, hA⟩ := hw.line_bound hg hν hS hp
  obtain ⟨B, hb, hB⟩ := hg.uniform_line hν hS hp
  refine ⟨A * (B * (1 + Real.exp u ^ 2)), fun P hP s hs => ?_⟩
  have he := Real.exp_pos s
  have hp' := (hw.spectrum hg hν hS hp hP).square_pos s
  have hh := (hB P hP _ he).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (pow_le_pow_left₀ he.le (Real.exp_le_exp.mpr hs) 2)) hb.le)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, profile, Real.exp_add, Real.exp_log hp',
    show Real.exp (3 * s) = Real.exp s ^ 3 by
      simpa using Real.exp_natCast_mul 3 s]
  calc
    _ ≤ Real.exp s ^ 3 * (A * line P (Real.exp s)) :=
      mul_le_mul_of_nonneg_left (hA P hP s) (by positivity)
    _ = A * (Real.exp s ^ 2 * line P (Real.exp s)) * Real.exp s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh ha) he.le

theorem density (hμ : μ ∈ clusterLaws ν S p) : Density (profile (axialSpectrum μ) w) := by
  obtain ⟨hd, ha, hb⟩ := hw.regularity hg hν hS hp hμ
  refine ⟨hd, ?_, profile_upper hν hS hp hμ hg (hw.spectrum hg hν hS hp hμ) hd, ha, hb⟩
  intro u
  obtain ⟨C, hh⟩ := hw.past_bound hg hν hS hp u
  exact ((integrableOn_exp_Iic u).const_mul C).mono' hd.continuous.rexp.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Iic).mono fun _ hs => hh μ hμ _ hs)

theorem continuous_mass :
    ContinuousOn (initialMass w) (clusterLaws ν S p) := by
  have := clusterLaws_metrizable hν hS hp
  let K := clusterLaws ν S p
  obtain ⟨C, hh⟩ := hw.past_bound hg hν hS hp 0
  rw [continuousOn_iff_continuous_domRestrict]
  have hc : Continuous (fun P : K => ∫ t in Iic (0 : ℝ),
      Real.exp (profile (axialSpectrum P.val) w t)) := by
    refine continuous_of_dominated (F := fun P : K => fun t =>
      Real.exp (profile (axialSpectrum P.val) w t))
      (fun P => ((hw.density hg hν hS hp P.property).past 0).aestronglyMeasurable)
      (fun P => (ae_restrict_mem measurableSet_Iic).mono fun _ ht => hh _ P.property _ ht)
      ((integrableOn_exp_Iic 0).const_mul C) ?_
    refine ae_of_all _ fun t => ?_
    have hs := continuousOn_iff_continuous_domRestrict.mp (hw.continuous_scale hg hν hS hp t)
    exact (continuous_const.add (hs.log fun P =>
      ((hw.spectrum hg hν hS hp P.property).square_pos t).ne')).rexp
  exact hc.congr fun _ => (zero_add _).symm

theorem experiment {ρ : Measure ℝ} {δ : FieldLaw 2 → ℝ} (hm : Moment ρ)
    (ha : ∀ P ∈ equality (clusterLaws ν S p) (timeAct p) δ,
      Comparison ρ (axialSpectrum P) w) : Experiment ν S p ρ w δ :=
  ⟨hm, fun _ => hw.spectrum hg hν hS hp, fun _ => hw.density hg hν hS hp,
    hw.continuous_mass hg hν hS hp, ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.SmoothWindow
end
