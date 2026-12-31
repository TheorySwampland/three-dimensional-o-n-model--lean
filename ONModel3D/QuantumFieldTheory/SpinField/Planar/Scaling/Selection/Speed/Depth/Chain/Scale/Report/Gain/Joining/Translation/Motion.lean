module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Phase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Exterior.Bounded
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
import Mathlib.Tactic.FieldSimp

/-! A lattice displacement through whole physical cells realizes the field translation exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Critical NonGaussian Stress.Fixed
open Equator.Window.Ramp.Budget.Trial.Smoothing.Spacing (jump continuous_jump)
open Recovery.Smooth.Exterior
open scoped BoundedContinuousFunction
open scoped Classical Topology

open StatisticalMechanics (continuous_shift)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {n : ℕ} {X Y : Observable}

/-- The shifted inner observation is the only dependence on x. -/
def pairing (μ : FieldLaw 2) (F G : Field 2 → ℝ) (x : Site) : ℝ :=
  ∫ ω, F (Meet.Restart.shift x ω) * G ω ∂μ.toMeasure

def liftField (S : LatticeFamily) (z : Spacing → Spacing) (a : Spacing)
    (σ : SpinConfiguration 2) := (z a).val • S a σ

theorem whole_cell (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    (x : Site) (σ : SpinConfiguration 2) :
    Meet.Restart.shift x (liftField S z (reciprocal n hn) σ) =
      liftField S z (reciprocal n hn) (StatisticalMechanics.shift (n • x) σ) := by
  let a := reciprocal n hn
  have ht := ((lattice_scaled hS z) a).2
  apply ContinuousLinearMap.ext
  intro g
  have hh := (Equiv.addLeft (n • x)).hasSum_iff.mpr (ht σ (Reference.translate x g))
  refine (hh.congr_fun ?_).unique (ht (StatisticalMechanics.shift (n • x) σ) g)
  intro y
  have he : (fun i => a.val * ((n • x + y) i : ℝ)) -
      (fun i => (x i : ℝ)) = fun i => a.val * (y i : ℝ) := by
    funext i
    simp [a,reciprocal,mul_add,(Nat.cast_pos.mpr hn : 0 < (n:ℝ)).ne']
  simp only [Function.comp_apply,Equiv.coe_addLeft,Reference.translate,
    SchwartzMap.compSubConstCLM_apply,he,StatisticalMechanics.shift]

theorem sample_pairing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hS : IsRawField S) (z : Spacing → Spacing) (hn : 0 < n)
    {F G : Field 2 → ℝ} (hf : Measurable F) (hg : Measurable G) (x : Site) :
    pairing (law ν S z (reciprocal n hn)) F G x =
      ∫ σ, (F ∘ liftField S z (reciprocal n hn)) (StatisticalMechanics.shift (n • x) σ) *
        (G ∘ liftField S z (reciprocal n hn)) σ ∂ν.toMeasure := by
  rw [pairing,law,ProbabilityMeasure.toMeasure_map,integral_map (f := fun ω => F (Meet.Restart.shift x ω) * G ω)
    ((lattice_scaled hS z) (reciprocal n hn)).1.aemeasurable
    ((hf.comp (Meet.Restart.measurable_shift x)).mul hg).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ => congrArg (fun ω =>
    F ω * G (liftField S z (reciprocal n hn) σ)) (whole_cell hS z hn x σ))

theorem lattice_difference (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : Continuous X) (hY : Continuous Y) (n b : ℕ) (u x : Site) :
    ((fwdDiff u)^[b] (fun y => ∫ σ, X (StatisticalMechanics.shift (n • y) σ) * Y σ
      ∂ν.toMeasure)) x =
      ∫ σ, jump (n • u) b X (StatisticalMechanics.shift (n • x) σ) * Y σ ∂ν.toMeasure := by
  induction b generalizing x with
  | zero => rfl
  | succ b ih =>
    have hi (y : Site) : Integrable (fun σ =>
        jump (n • u) b X (StatisticalMechanics.shift (n • y) σ) * Y σ) ν.toMeasure :=
      (IsBoundedObservable.of_continuous
        (((continuous_jump hX b _).comp (continuous_shift _)).mul hY)).integrable ν
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,← integral_sub (hi _) (hi _)]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    have he : StatisticalMechanics.shift (n • (x+u)) σ =
        StatisticalMechanics.shift (n • u) (StatisticalMechanics.shift (n • x) σ) := by
      funext i
      simp only [StatisticalMechanics.shift,smul_add,add_assoc]
    dsimp only
    rw [he,jump,Pi.sub_apply,Function.comp_apply,sub_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
