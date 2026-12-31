module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.ReflectionForm
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Promote real radial reflection to paired complex cylinders. The
crossed imaginary terms cancel by the common inversion, not by
assuming independence of the two families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical Scaling
open Recovery
open Recovery.Cell (Row atom read information)
open Recovery.Strong.Mesh (field)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open QFTInfra.Foundation Reference
open Recovery.Layer.Match
open Stress.Multiple.Expansion.Window (kelvin)
open scoped ComplexConjugate BoundedContinuousFunction

variable {I : Type} {μ : FieldLaw 2} {Δ : ℝ} {u v : I → SpinTest 2}

private theorem cylinder (hp : Sphere.Positive μ Δ) (hc : Stress.ConformalLaw μ Δ)
    {s : Finset I} {F : (↥s → ℝ) →ᵇ ℂ} {X Y : Sphere.Row}
    (hx : X.inside) (hy : Y.inside) (hs : X.square μ) (ht : Y.square μ)
    (h : ∀ ω, (Reflection.form u v s F ω).re =
      X.apply ω*(X.invert Δ).apply ω + Y.apply ω*(Y.invert Δ).apply ω)
    (h' : ∀ ω, (Reflection.form u v s F ω).im =
      Y.apply ω*(X.invert Δ).apply ω - X.apply ω*(Y.invert Δ).apply ω) :
    (∫ ω, Reflection.form u v s F ω ∂μ.toMeasure) ∈ Reflection.positive := by
  have hr := (Reflection.form u v s F).integrable μ.toMeasure
  have hs' := hs.invert hc hx.good
  have ht' := ht.invert hc hy.good
  constructor
  · have hi : (∫ ω, Reflection.form u v s F ω ∂μ.toMeasure).im = (∫ ω, (Reflection.form u v s F ω).im ∂μ.toMeasure) := (integral_im hr).symm
    rw [hi]
    simp_rw [h']
    rw [integral_sub (ht.product hs') (hs.product ht')]
    exact sub_eq_zero.mpr (Sphere.Row.reflected_symm hc hx.good hy.good)
  have hi : (∫ ω, Reflection.form u v s F ω ∂μ.toMeasure).re = (∫ ω, (Reflection.form u v s F ω).re ∂μ.toMeasure) := (integral_re hr).symm
  rw [hi]
  simp_rw [h]
  rw [integral_add (hs.product hs') (ht.product ht')]
  exact add_nonneg (hp.nonneg hc hx hs) (hp.nonneg hc hy ht)

theorem radial (hp : Sphere.Positive μ Δ) (hc : Stress.ConformalLaw μ Δ)
    (j : I → Fin 2) {f : I → RealTest} (hf : Sphere.Inside f) :
    Reflection.FinitePositive μ (fun i => componentTest (j i) (f i))
      (fun i => componentTest (j i) (kelvin Δ (f i))) := by
  intro s F
  let X : Sphere.Row := {
    index := ↥s
    color := fun i => j i.val
    test := fun i => f i.val
    rule := fun x => (F x).re
    continuous := Complex.continuous_re.comp F.continuous }
  let Y : Sphere.Row := {
    index := ↥s
    color := fun i => j i.val
    test := fun i => f i.val
    rule := fun x => (F x).im
    continuous := Complex.continuous_im.comp F.continuous }
  have hb (M : Sphere.Row) (h : ∀ x, |M.rule x| ≤ ‖F‖) : M.square μ := by
    refine Integrable.of_bound ((M.continuous_apply.pow 2).aestronglyMeasurable) (‖F‖^2)
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h _) _
  refine cylinder (X := X) (Y := Y) hp hc (fun i => hf i.val) (fun i => hf i.val)
    (hb _ fun x => (Complex.abs_re_le_norm (F x)).trans (F.norm_coe_le_norm x))
    (hb _ fun x => (Complex.abs_im_le_norm (F x)).trans (F.norm_coe_le_norm x)) ?_ ?_
  · intro ω
    rw [Reflection.form_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
    exact congrArg₂ (· + ·) (mul_comm _ _) (mul_comm _ _)
  intro ω
  rw [Reflection.form_apply,Complex.mul_im,Complex.conj_re,Complex.conj_im,neg_mul,← sub_eq_add_neg]
  exact congrArg₂ (· - ·) (mul_comm _ _) (mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
