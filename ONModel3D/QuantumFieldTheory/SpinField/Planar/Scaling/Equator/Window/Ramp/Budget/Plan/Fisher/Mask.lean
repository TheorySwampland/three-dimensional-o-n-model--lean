module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Endpoint
import all ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Joint

/-! # Fisher budget on an entire white panel

All sites start at the same precision and move with the same velocity.
An arbitrary magnetic prefix restricts the prior throughout the motion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open LayerBridge.Exterior (read continuous_read)
open Budget.Trial
open Stress.Fixed.Construction.Posterior.Precision (signal)
open ProbabilityTheory InformationTheory
open scoped ENNReal

abbrev Axis (W : Finset Site) := ↥W × Fin 2

def color (W : Finset Site) (i : Axis W) (σ : Channel.Field) := Channel.signal i.1.val σ i.2

def speed (W : Finset Site) (X a : ℝ) (_ : Axis W) := a / X

theorem color_continuous (W : Finset Site) (i : Axis W) : Continuous (color W i) :=
  (continuous_apply i.2).comp (Channel.continuous_signal i.1.val)

theorem color_on {V W : Finset Site} (hw : W ⊆ V) (i : Axis W) :
    DependsOn (color W i) (V : Set Site) := by
  intro σ τ h
  simp only [color, Channel.signal, h i.1.val (hw i.1.property)]

variable {μ : Channel.State} {V P W : Finset Site} {D : Finset Label}
    {A : Finset Magnetic.Tag} {X a : ℝ}

private theorem mask_single {E : Type} [MeasurableSpace E] (hx : 0 < X) (ha : 0 < a)
    (w : Axis W → ℝ) (hw : ∀ i, w i ≤ 1)
    (ρ : Channel.State) (π : ProbabilityMeasure E) (T : E → Channel.State)
    (ht : Measurable fun e => (T e).toMeasure)
    (hm : ρ.toMeasure = (⟨fun e => (T e).toMeasure, ht⟩ : Kernel E Channel.Field) ∘ₘ π.toMeasure) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, ENNReal.ofReal (∑ i, w i *
      Shell.Fisher.extra ρ π T (color W) (speed W X a) (speed W X a) t i)) ≤
      ENNReal.ofReal (2 * (X / a)) *
        (∫⁻ e, klDiv ((T e).toMeasure.map (read W)) (ρ.toMeasure.map (read W)) ∂π.toMeasure) := by
  let v := speed W X a
  let S := Shell.Fisher.curve (color W) v v 1
  let Z := read (N := 2) W
  let R := signal S ∘ fillRegion W PhaseDiagram.XY.aligned
  have hv : 0 ≤ v := fun _ => (div_pos ha hx).le
  have hb := (div_pos hx ha).le
  have he : ∀ σ, signal S σ = R (Z σ) := by
    intro σ
    funext j
    simp only [R, Z, signal, Function.comp_apply, S, Shell.Fisher.curve, Shell.Fisher.draw,
      color, Channel.signal, fillRegion, j.1.property, dite_true]
    rfl
  have hs (j) : Continuous (S j) := continuous_const.mul (color_continuous W j)
  have hr : Measurable R := ((continuous_pi hs).comp (continuous_fill W PhaseDiagram.XY.aligned)).measurable
  have hd := Shell.Fisher.endpoint ρ π T ht (color_continuous W) hv hv hm
    (continuous_read W).measurable hr he
  have hw' (i) : w i ≤ X / a * v i := by
    change w i ≤ X / a * (a / X)
    rw [div_mul_div_cancel₀ ha.ne', div_self hx.ne']
    exact hw i
  refine (Shell.Fisher.mask ρ π T ht (color_continuous W) hv hv hm hb w hw').trans ?_
  rw [← mul_assoc, mul_comm (X / a), ENNReal.ofReal_mul (mul_nonneg zero_le_two hb)]
  exact mul_le_mul_right hd _

theorem mask (hx : 0 < X) (ha : 0 < a) (hμ : ResamplesWindow betaChi V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hA : ∀ j ∈ A, j.2.1 ⊆ W) (w : Axis W → ℝ) (hw' : ∀ i, w i ≤ 1) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, ∫⁻ p, ENNReal.ofReal (∑ i, w i *
      Shell.Fisher.more μ X V D.toLeft (P \ D.toLeft) D.toRight A (color W)
        (speed W X a) (speed W X a) p t i) ∂Magnetic.law μ X A) ≤
      ENNReal.ofReal (2 * (X / a) * cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  let Q := P \ D.toLeft
  have hQ : Q ⊆ V := sdiff_subset.trans hp
  have hm : Measurable (fun q : ℝ × Magnetic.Sample => ENNReal.ofReal (∑ i, w i *
      Shell.Fisher.more μ X V D.toLeft Q D.toRight A (color W)
        (speed W X a) (speed W X a) q.2 q.1 i)) :=
    (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
      (Shell.Fisher.measurable_more μ X _ hQ _ _ (color_continuous W) _ _ i)).ennreal_ofReal
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ENNReal.ofReal_mul (mul_nonneg zero_le_two (div_pos hx ha).le)]
  refine le_trans ?_ (mul_le_mul_right (information X hμ hp hw hd hpw hA) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  exact mask_single hx ha w hw'
    (Magnetic.state μ X V D.toLeft D.toRight A p)
    (Magnetic.angleLaw μ X V D.toLeft D.toRight A p Q)
    (Magnetic.refined μ X V D.toLeft D.toRight A p Q)
    (Magnetic.refined_measurable ..) (Magnetic.mixture μ X D.toRight A p hQ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher
end
