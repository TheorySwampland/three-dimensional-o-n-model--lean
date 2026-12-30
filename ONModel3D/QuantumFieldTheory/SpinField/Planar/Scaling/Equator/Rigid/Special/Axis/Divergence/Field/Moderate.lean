module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Vector
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.L2Space

/-! Functions of polynomial growth of finitely many field values. They are
square integrable, uniformly along a sequence of lattice laws. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law
open Stress.Shear.Net.Law.Limit (Motion Stage Tame Path)
open scoped Topology OnePoint

/-- The values of the field on finitely many tests of prescribed colours. -/
@[expose] def values {L : Type} (col : L → Fin 2) (g : L → RealTest) (ω : Field 2) (l : L) : ℝ :=
  ω (componentTest (col l) (g l))

/-- Polynomial growth of a function of finitely many real variables. -/
@[expose] def Moderate {L : Type} [Fintype L] (h : (L → ℝ) → ℝ) : Prop :=
  Continuous h ∧ ∃ (C : ℝ) (d : ℕ), 0 ≤ C ∧ ∀ y, |h y| ≤ C * (1 + ∑ l, |y l|)^d

variable {ν : Grid.Law} {μ : FieldLaw 2} {S : LatticeFamily} {z : Spacing → Spacing}
    {e : ℕ → Spacing} {L : Type} [Fintype L] (col : L → Fin 2) (g : L → RealTest)

omit [Fintype L] in
theorem measurable_values : Measurable (values col g) :=
  Measurable.of_eval fun l =>
    (continuous_eval_const (F := Field 2) (componentTest (col l) (g l) : SpinTest 2)).measurable

theorem still {f : RealTest} (hf : HasCompactSupport ⇑f) : Motion (fun _ => f) f := by
  obtain ⟨p,hp,_⟩ := Limit.cap_of_compact hf
  refine ⟨hf,fun _ => hf,p,hp,fun ε hε => .of_forall fun _ y => ?_⟩
  rw [sub_self,abs_zero]
  exact mul_nonneg hε.le (hp.2 y)

/-- A moderate function of coordinates with controlled moments is tame. -/
theorem Moderate.tame {I : Type} [Fintype I] {P : Stage → ProbabilityMeasure (I → ℝ)}
    {h : (L → ℝ) → ℝ} (hh : Moderate h) (r : L → I)
    (ht : ∀ l, Tame P fun _ x => x (r l)) : Tame P (fun _ x => h fun l => x (r l)) := by
  obtain ⟨hc,C,d,hC,hb⟩ := hh
  have h₁ : Tame P (fun _ x => C * (1 + ∑ l, |x (r l)|)^d) :=
    (Tame.constant P C).mul (((Tame.constant P 1).add
      (Tame.sum Finset.univ fun l => (ht l).abs)).pow d)
  refine h₁.dominated ?_ fun a x => (hb _).trans (le_abs_self _)
  exact hc.comp (continuous_pi fun l => (continuous_apply _).comp continuous_snd)

private theorem lp_of_square {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} {f : Ω → ℝ} {B : ℝ}
    (hf : Measurable f) (hi : Integrable (fun ω => |f ω|^2) ρ) (hb : (∫ ω, |f ω|^2 ∂ρ) ≤ B) :
    MemLp f 2 ρ ∧ lpNorm f 2 ρ ≤ √B := by
  refine ⟨(memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hi,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofNat,← one_div,← Real.sqrt_eq_rpow]
  refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) hb)
  simp only [Real.norm_eq_abs,Real.rpow_ofNat]

theorem moderate_lp (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    (hgc : ∀ l, HasCompactSupport ⇑(g l)) {h : (L → ℝ) → ℝ} (hh : Moderate h) :
    ∃ B : ℝ, MemLp (fun ω => h (values col g ω)) 2 μ.toMeasure ∧
      ∀ᶠ j in atTop, MemLp (fun σ => h (values col g ((z (e j)).val • S (e j) σ))) 2 ν.toMeasure ∧
        lpNorm (fun σ => h (values col g ((z (e j)).val • S (e j) σ))) 2 ν.toMeasure ≤ B := by
  have hj := Limit.joint (fun j => FirstZero.law_regular hν hS z (e j)) hl col
    (g := fun _ => g) (f := g) (fun l => still (hgc l))
  obtain ⟨P,r,B,hP,hPq,hPp⟩ := hj.path
  obtain ⟨C,hC⟩ := (hh.tame id hP.tame).moment Set.univ isCompact_univ 2
  have hm : Measurable h := hh.1.measurable
  have hk (ρ : FieldLaw 2) (hi : Integrable (fun y => |h y|^2) (Limit.project ρ col g).toMeasure)
      (hb : (∫ y, |h y|^2 ∂(Limit.project ρ col g).toMeasure) ≤ C) :
      Integrable (fun ω => |h (values col g ω)|^2) ρ.toMeasure ∧
        (∫ ω, |h (values col g ω)|^2 ∂ρ.toMeasure) ≤ C := by
    have hp := Limit.project_preserving ρ col g
    refine ⟨hp.integrable_comp_of_integrable hi,?_⟩
    exact (Limit.integral_of_preserving hp (F := fun y => |h y|^2) (hm.abs.pow_const 2)).symm.le.trans hb
  refine ⟨√C,?_,?_⟩
  · have h₁ := hC ∞ (Set.mem_univ _)
    rw [hPq] at h₁
    have h₂ := hk μ h₁.1 h₁.2
    exact (lp_of_square (hm.comp (measurable_values col g)) h₂.1 h₂.2).1
  filter_upwards [hPp] with j h₀
  have h₁ := hC (j : Stage) (Set.mem_univ _)
  rw [h₀] at h₁
  have h₂ := hk (law ν S z (e j)) h₁.1 h₁.2
  have hs : MeasurePreserving (fun σ => (z (e j)).val • S (e j) σ) ν.toMeasure (law ν S z (e j)).toMeasure :=
    ⟨(lattice_scaled hS z _).1,rfl⟩
  have hf : Measurable fun ω => |h (values col g ω)|^2 :=
    (hm.comp (measurable_values col g)).abs.pow_const 2
  exact lp_of_square ((hm.comp (measurable_values col g)).comp hs.measurable)
    (hs.integrable_comp_of_integrable h₂.1)
    ((Limit.integral_of_preserving hs hf).symm.le.trans h₂.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
