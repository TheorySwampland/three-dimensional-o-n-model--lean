module

public import ONModel3D.StatisticalMechanics.Cylinder.Bias.Norm

/-! A bounded measurable rotation invariant test sees only the radial part of the field tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw fieldFactor fieldFactor_pos)
open Shape (Phi Phi_pos radialError)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {T : Type} [AddCommGroup T] [Fintype T]
  {β h m ρ C : ℝ} {F : PeriodicConfig N T → ℝ}

def spin (g : GroupO N) (σ : PeriodicConfig N T) : PeriodicConfig N T :=
  fun x => Frame.act g (σ x)

def Invariant (F : PeriodicConfig N T → ℝ) : Prop :=
  ∀ (g : GroupO N) σ, F (spin g σ) = F σ

theorem Invariant.rotate (hF : Invariant F) (β : ℝ) (q : Site →+ T) (e : Spin N) (H : ℝ) :
    (∫ σ, F σ * Real.exp (H * ⟪e.val, torusMean σ⟫_ℝ) ∂(torusLaw N β q).toMeasure) =
      ∫ σ, F σ * Real.exp (H * torusMean σ 0) ∂(torusLaw N β q).toMeasure := by
  let U := Vacuum.orthogonal (Frame.pick e)
  have he : U (Direction.north N).val = e.val :=
    congrArg Subtype.val (Frame.pick_spec e)
  have hf (σ : PeriodicConfig N T) : F (fun x => rotateSpin U (σ x)) = F σ :=
    hF (Frame.pick e) σ
  rw [← Charge.integral_torusLaw_rotate β q U]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  simp only [hf, Shape.torusMean_rotate, ← he, U.inner_map_map]
  simp [Direction.north, EuclideanSpace.inner_single_left]

theorem Invariant.field (hi : Invariant F) (hm : Measurable F) (hb : ∀ σ, ‖F σ‖ ≤ C)
    (β : ℝ) (q : Site →+ T) (h : ℝ) :
    (∫ σ, F σ ∂(fieldLaw β q (0 : Fin N) h).toMeasure) =
      ∫ σ, F σ * weight N β q h σ ∂(torusLaw N β q).toMeasure := by
  let H := h * Fintype.card T
  let G (e : Spin N) (σ : PeriodicConfig N T) := Real.exp (H * ⟪e.val,torusMean σ⟫_ℝ)
  have hc : Continuous (Function.uncurry G) :=
    (continuous_const.mul ((continuous_subtypeVal.comp continuous_fst).inner
      ((continuous_torusMean N T).comp continuous_snd))).rexp
  have hg : Integrable (Function.uncurry fun e σ => F σ * G e σ)
      ((sphereLaw N).prod (torusLaw N β q).toMeasure) :=
    (FixedCenter.Large.Charge.integrable_of_continuous _ hc).bdd_mul (c := C)
      (hm.comp measurable_snd).aestronglyMeasurable (ae_of_all _ fun p => hb p.2)
  have he := integral_integral_swap hg
  simp only [G, hi.rotate, integral_const, probReal_univ, one_smul,
    integral_const_mul, Shape.integral_spin] at he
  rw [Activation.integral_fieldLaw]
  simp only [weight, Shape.total_eq, ← mul_assoc h (Fintype.card T : ℝ), ← mul_div_assoc,
    integral_div]
  exact congrArg (· / fieldFactor β q (0 : Fin N) h) he

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Bias
end
