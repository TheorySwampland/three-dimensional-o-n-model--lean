module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling.Record
import Mathlib.Probability.Independence.Integration

/-! For disjoint panels the noise fields are independent before adding
the common spin signal. Integrating over that signal last retains
exactly the original spin correlation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report White.Predict
open Gap.Report (Test)
local notation "Ω" => SpinConfiguration 2

open ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five

variable {L R : Ramp.Panel}

theorem independent_draws (hl : Disjoint L.support R.support) :
    IndepFun (draws R) (draws L) Ramp.White.noise := by
  let S (Y : Ramp.Panel) := Set.range (label Y)
  have hd : Disjoint (S R) (S L) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    have he : j.val = i.val := (Prod.mk.inj hj).1
    exact Finset.disjoint_left.mp hl j.property (he.symm ▸ i.property)
  have hi : iIndepFun (fun j (w : Ramp.White.Tag → Ramp.Channel.Vector) => w j)
      Ramp.White.noise :=
    iIndepFun_infinitePi (P := fun _ => Heat.noise (Fin 2))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hs := hi.indepFun_set _ _ hd (fun i => measurable_pi_apply i)
  let read (Y : Ramp.Panel) (u : S Y → Ramp.Channel.Vector) := fun i : Coord Y =>
    u ⟨label Y i.1,Set.mem_range_self _⟩ i.2
  have hm (Y : Ramp.Panel) : Measurable (read Y) := Measurable.of_eval fun i =>
    (measurable_pi_apply i.2).comp
      (measurable_pi_apply (⟨label Y i.1,Set.mem_range_self _⟩ : S Y))
  exact hs.comp (hm R) (hm L)

theorem triple (ν : ProbabilityMeasure Ω) (X : ℝ)
    (hl : Disjoint L.support R.support)
    {Z : Gaussian.Table (Coord R) → ℝ} {F : Gaussian.Table (Coord L) → ℝ}
    (hz : Test Z 1) (hf : Test F 1) :
    (∫ p, Z (Ramp.White.panel R p.2) * F (Ramp.White.panel L p.2) ∂Ramp.White.law ν X) =
      ∫ σ, Gaussian.smooth Z (vector X R σ) * Gaussian.smooth F (vector X L σ)
        ∂ν.toMeasure := by
  refine (by_noise ν X ((hz.comp ((Ramp.White.measurable_panel R).comp measurable_snd)).mul
    (hf.comp ((Ramp.White.measurable_panel L).comp measurable_snd)))).trans ?_
  apply integral_congr_ae
  filter_upwards with σ
  let z := fun v => Z (v + vector X R σ)
  let f := fun v => F (v + vector X L σ)
  have hm : Measurable z := hz.1.comp (measurable_id.add measurable_const)
  have hn : Measurable f := hf.1.comp (measurable_id.add measurable_const)
  have hi := (independent_draws hl).comp hm hn
  have hz' := hm.comp (draws_preserving R).measurable
  have hf' := hn.comp (draws_preserving L).measurable
  simp only [Function.comp_apply,panel_eq]
  refine (hi.integral_mul_eq_mul_integral hz'.aestronglyMeasurable
    hf'.aestronglyMeasurable).trans ?_
  exact congrArg₂ (· * ·) (noise_mean X R σ hz) (noise_mean X L σ hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel
end
