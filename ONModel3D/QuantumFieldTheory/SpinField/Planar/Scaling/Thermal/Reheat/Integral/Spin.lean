module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Riemann.Window
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.WardGrid
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import Mathlib.MeasureTheory.Integral.Pi

/-! Exact cell quadrature for a magnetic word of any fixed length.
The identity holds on each configuration before applying the Gibbs law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral

open Critical Filter MeasureTheory QFTInfra.Foundation
open Collision (cell rounded measurable_rounded measurable_cell integrable_rounded)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open StatisticalMechanics.PhaseDiagram (continuous_spin)

variable {S : LatticeFamily} {a : Spacing} {n : ℕ}

def leg (a : Spacing) (l : Fin 2) (f : RealTest) (σ : SpinConfiguration 2) (x : Point 2) : ℝ :=
  f (rounded a x) * (σ (cell a x)).val l

def tensor (a : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest)
    (σ : SpinConfiguration 2) (x : Config 2 n) : ℝ :=
  ∏ i, leg a (l i) (f i) σ (x i)

theorem measurable_leg (a : Spacing) (l : Fin 2) (f : RealTest) :
    Measurable (Function.uncurry (leg a l f)) := by
  have hm : Measurable (fun u : SpinConfiguration 2 × Site => (u.1 u.2).val l) :=
    measurable_from_prod_countable_left fun i =>
      ((EuclideanSpace.proj l).continuous.comp (continuous_spin 2 i)).measurable
  exact ((f.continuous.measurable.comp (measurable_rounded a)).comp measurable_snd).mul
    (hm.comp (measurable_fst.prodMk ((measurable_cell a).comp measurable_snd)))

theorem leg_le (a : Spacing) (l : Fin 2) (f : RealTest) (σ : SpinConfiguration 2) (x : Point 2) :
    ‖leg a l f σ x‖ ≤ |f (rounded a x)| := by
  rw [leg,norm_mul,Real.norm_eq_abs (f _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    ((PiLp.norm_apply_le (σ (cell a x)).val l).trans_eq (norm_eq_of_mem_sphere _))

theorem leg_integral (hS : IsRawField S) (ha : a.val ≤ 1)
    (l : Fin 2) (f : RealTest) (σ : SpinConfiguration 2) :
    S a σ (componentTest l f) = ∫ x, leg a l f σ x := by
  have hi : Integrable (leg a l f σ) :=
    (integrable_rounded f ha).abs.mono'
      ((measurable_leg a l f).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (leg_le a l f σ))
  refine Eq.trans ?_ (OrderedPhase.integral_grid_real a
    (fun i => f (latticePoint a.val i) * (σ i).val l) hi).symm
  symm
  apply HasSum.tsum_eq
  refine ((hS a).2 σ (componentTest l f)).congr_fun fun i => ?_
  erw [inner_componentTest,show (⟨1,zero_lt_one⟩ : Spacing).val = 1 from rfl,mul_one]
  rfl

theorem tensor_measurable (a : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Measurable (Function.uncurry (tensor a l f)) := by
  have hj (i : Fin n) : Measurable (fun p : SpinConfiguration 2 × Config 2 n =>
      leg a (l i) (f i) p.1 (p.2 i)) := by
    have hv : Measurable (fun p : SpinConfiguration 2 × Config 2 n => (p.1,p.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    simpa only [Function.comp_def,Function.uncurry] using! (measurable_leg a (l i) (f i)).comp hv
  unfold Function.uncurry tensor
  exact Finset.measurable_fun_prod Finset.univ fun i _ => hj i

theorem tensor_integrable (ν : Collision.State) (ha : a.val ≤ 1)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    Integrable (Function.uncurry (tensor a l f)) (ν.toMeasure.prod volume) := by
  let g (i : Fin n) (x : Point 2) := |f i (rounded a x)|
  have hi : Integrable (fun x : Config 2 n => ∏ i, g i (x i)) :=
    Integrable.fintype_prod (f := g) (μ := fun _ => volume)
      (fun i => (integrable_rounded (f i) ha).abs)
  have hm := tensor_measurable a l f
  refine (hi.comp_snd ν.toMeasure).mono' hm.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry,tensor,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => leg_le a (l i) (f i) _ _)

theorem tensor_integral (hS : IsRawField S) (ha : a.val ≤ 1)
    (z : Spacing) (l : Fin n → Fin 2) (f : Fin n → RealTest) (σ : SpinConfiguration 2) :
    (∏ i, (z.val • S a σ) (componentTest (l i) (f i))) =
      z.val ^ n * ∫ x, tensor a l f σ x := by
  simp only [smul_apply,smul_eq_mul,leg_integral hS ha,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact congrArg (z.val ^ n * ·)
    (integral_fintype_prod_eq_prod (μ := fun _ => volume)
      (fun i => leg a (l i) (f i) σ)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Integral
