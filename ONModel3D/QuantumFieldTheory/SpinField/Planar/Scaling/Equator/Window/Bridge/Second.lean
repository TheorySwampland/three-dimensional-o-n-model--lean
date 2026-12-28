module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Definition

/-! Join the bottom table to the two variable reports before
applying the bridge comparison. The two observation laws are
averaged in their conditional order. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open NonGaussian.Bridge NonGaussian.Bridge.Prediction
open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Stress.Fixed.Construction.Posterior
variable {I E K L R : Type} [Fintype I] [Fintype E] [DecidableEq I]
    [Fintype K] [Fintype L] [Fintype R]
namespace Channel
variable (A : Channel I K) (B : Channel I L) (C : Channel I R)
    (g : NonGaussian.Bridge.Graph I E) (S : Finset I) (ξ : I → Spin 2) (y : K → ℝ)

def law : ProbabilityMeasure (I → Spin 2) := ⟨A.posterior g S ξ y, inferInstance⟩

def scalar (k : K) (η : I → Spin 2) := A.input S ξ η k

omit [Fintype I] in
theorem scalar_cont (k : K) : Continuous (A.scalar S ξ k) :=
  (continuous_apply k).comp (A.input_cont S ξ)

omit [Fintype I] in
theorem join_input : (A.join B).input S ξ = Joined.both (A.input S ξ) (B.input S ξ) := by
  funext η k
  cases k <;> rfl

omit [Fintype I] in
theorem two_scalar (h k : ℝ) :
    Precision.two (A.scalar S ξ) (B.scalar S ξ) h k =
    ((A.scale (Real.sqrt h)).join (B.scale (Real.sqrt k))).scalar S ξ := by
  funext j η
  cases j <;> simp [Precision.two,Precision.scale,scalar,input,signal,scale,join,mul_assoc]

theorem successive (F : (I → Spin 2) → ℝ)
    (p : Precision.Sample (I → Spin 2) L) :
    Precision.mean (A.law g S ξ y) (B.scalar S ξ) (fun η => F (splice S η ξ)) p =
      (A.join B).forecast g S ξ (Sum.elim y (Precision.report (B.scalar S ξ) p)) F := by
  rw [forecast,posterior,A.join_input]
  exact Joined.successive (hidden g S ξ).toMeasure (A.input_cont S ξ).measurable
    (B.input_cont S ξ).measurable y (Precision.report (B.scalar S ξ) p) _

theorem successive_cov (i j : Fin 2) (a b : I) (u v : ℝ)
    (p : Precision.Sample (I → Spin 2) L) :
    Precision.cov (A.law g S ξ y) (B.scalar S ξ)
      (fun η => u * coord i a (splice S η ξ)) (fun η => v * coord j b (splice S η ξ)) p =
    (u*v) * (A.join B).cov g S ξ (Sum.elim y (Precision.report (B.scalar S ξ) p)) i j a b := by
  rw [Precision.cov]
  rw [show ((fun η => u * coord i a (splice S η ξ)) * (fun η => v * coord j b (splice S η ξ))) =
        (fun η => u * coord i a (splice S η ξ) * (v * coord j b (splice S η ξ))) from rfl,
    A.successive B g S ξ y (fun σ => u * coord i a σ * (v * coord j b σ)),
    A.successive B g S ξ y (fun σ => u * coord i a σ),
    A.successive B g S ξ y (fun σ => v * coord j b σ), cov]
  simp only [forecast,mul_mul_mul_comm u _ v, integral_const_mul]
  ring

theorem conditional_cross (i j : Fin 2) (a b : I) (u v : ℝ) :
    Precision.cross (A.law g S ξ y) (B.scalar S ξ)
      (fun η => u * coord i a (splice S η ξ)) (fun η => v * coord j b (splice S η ξ)) =
      (u*v)^2 * ∫ z, |(A.join B).cov g S ξ (Sum.elim y z) i j a b|^2
        ∂Heat.observed (A.posterior g S ξ y) (B.input S ξ) 1 := by
  have hc : Continuous (fun z : L → ℝ => Sum.elim y z) := by
    apply continuous_pi
    intro k
    cases k with
    | inl k => exact continuous_const
    | inr k => exact continuous_apply k
  have hm : Measurable (fun z => |(A.join B).cov g S ξ (Sum.elim y z) i j a b|^2) := by
    have h := ((A.join B).cov_cont g S i j a b).comp
      (show Continuous (fun z : L → ℝ => (ξ, Sum.elim y z)) from continuous_const.prodMk hc)
    simpa only [Function.comp_def,Pi.pow_def] using (h.abs.pow 2).measurable
  rw [Heat.observed,integral_map (Heat.measurable_read (B.input_cont S ξ).measurable 1).aemeasurable
    hm.aestronglyMeasurable,← integral_const_mul, Precision.cross]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [A.successive_cov, mul_pow,sq_abs]
  rfl

theorem cross_read (i j : Fin 2) (a b : I) (u v : ℝ) :
    (∫ y, Precision.cross (A.law g S ξ y) (B.scalar S ξ)
      (fun η => u * coord i a (splice S η ξ)) (fun η => v * coord j b (splice S η ξ))
        ∂A.reports g S ξ) =
      (u*v)^2 * ∫ w, |(A.join B).cov g S ξ w i j a b|^2 ∂(A.join B).reports g S ξ := by
  have hc := ((A.join B).cov_cont g S i j a b).comp
    (show Continuous (fun z : K ⊕ L → ℝ => (ξ,z)) by fun_prop)
  have hb : Bounded (fun w => (A.join B).cov g S ξ w i j a b) :=
    ⟨by simpa only [Function.comp_def] using hc.measurable, 2,
      fun _ => (A.join B).cov_bound g S _ _ i j a b⟩
  simp_rw [A.conditional_cross]
  rw [integral_const_mul,reports,reports,A.join_input]
  exact congrArg ((u*v)^2 * ·) (Joined.average (hidden g S ξ).toMeasure
    (A.input_cont S ξ).measurable (B.input_cont S ξ).measurable (hb.abs.pow 2))

end Channel

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
