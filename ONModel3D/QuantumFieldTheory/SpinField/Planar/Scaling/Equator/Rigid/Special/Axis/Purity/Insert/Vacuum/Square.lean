module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Genuine
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Operator

/-! The squared norm of a real reading acting on the vacuum is a single
expectation. Reflecting the translated reading in the initial plane gives
the second factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Recovery.Plane (face)
open Planar.Recovery.Plane.Sheet.Mirror.Time (Bounded project_test readLp_ae)
open Thermal.Bond (shift_preserves)
open scoped ComplexConjugate
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

local notation "Ω" => UniqueCFT.Entropy.Planar.vacuum face ν.toMeasure
local notation "test" => Planar.Recovery.Plane.Sheet.Mirror.Time.observe

private theorem observe_one (hb : Bounded (fun _ : Config => (1 : ℂ))) :
    test ν (fun _ => 1) measurable_const hb = Ω := by
  have h : Measurable[face] (fun _ : Config => (1 : ℂ)) := measurable_const
  refine Subtype.ext (Lp.ext ?_)
  exact ((Lp.ext_iff.mp (project_test ν _ h hb)).trans (readLp_ae ν _ h hb)).trans
    (UniqueCFT.Entropy.Planar.vacuum_ae _ _).symm

theorem square {F : Observable} (hF : IsBoundedObservable F)
    {r a : ℕ} (hd : DependsOn F (box r : Set Site)) (ha : r ≤ a) :
    ‖sandwich hν hF a a Ω‖^2 =
      ∫ σ, flip (above F a) σ * above F a σ ∂ν.toMeasure := by
  have hv : Measurable[face] (fun _ : Config => (1 : ℂ)) := measurable_const
  have hb : Bounded (fun _ : Config => (1 : ℂ)) := ⟨1,fun _ => (norm_one).le⟩
  have h := Plays.sandwich hν hF (hd.mono fun _ hu => box_band hu) ha ha
  have h' := Plays.sandwich hν (flip_bounded hF)
    ((flip_depends hd).mono fun _ hu => box_band hu) ha ha
  have hp := power_inner (P := fun σ => (flip F σ : ℂ)) (Q := fun σ => (F σ : ℂ)) h' h
    hv measurable_const hb 1
  rw [observe_one hb,pow_one,← sandwich_adjoint hν hF a a,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K] at hp
  have hm : AEStronglyMeasurable (fun σ => ((flip (above F a) σ * above F a σ : ℝ) : ℂ)) ν.toMeasure :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((flip_bounded (above_bounded hF a)).1.mul (above_bounded hF a).1).aestronglyMeasurable
  have ht := pull (shift_preserves hν (lift (a+a))) hm
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow,← integral_complex_ofReal,ht]
  refine hp.trans ?_
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [show (1:ℕ) = 0+1 from rfl,word_succ,flip_above,below_lift,Complex.ofReal_mul]
  simp only [word,mul_zero,Finset.range_zero,Finset.prod_empty,mul_one,map_one,one_mul,above]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
