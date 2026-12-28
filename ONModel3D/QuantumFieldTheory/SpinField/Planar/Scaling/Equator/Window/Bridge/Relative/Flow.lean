module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Fisher.Difference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Run all arriving labels at the same relative precision. Averaging
the squared posterior differences costs half the number of scalar
coordinates, or one per site for the two-axis panel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Ramp Ramp.Budget.Trial Ramp.Shell.Fisher
open Ramp.Budget.Plan.Fisher (input continuous_input cmi_increment)
open UniqueCFT.Entropy (cmi)
open Magnetic (old labels Sample Tag)

variable {Ω : Type} [MeasurableSpace Ω] {B : ℝ}

theorem integrated (μ : Measure Ω) [IsFiniteMeasure μ] (g : ℝ → Ω → ℝ)
    (hm : Measurable (Function.uncurry g)) (hn : ∀ t z, 0 ≤ g t z)
    (hi : ∀ t, Integrable (g t) μ)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, (∫ z, g t z ∂μ) ≤ B) :
    (∫ z, (∫ t in (0:ℝ)..1, g t z) ∂μ) ≤ B := by
  let ν := volume.restrict (Set.Ioc (0:ℝ) 1)
  have hv : ∀ᵐ t ∂ν, t ∈ Set.Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ h => ⟨h.1.le,h.2⟩
  have hp : Integrable (Function.uncurry g) (ν.prod μ) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨.of_forall hi,?_⟩
    change Integrable (fun t => ∫ z, ‖g t z‖ ∂μ) ν
    simp_rw [Real.norm_of_nonneg (hn _ _)]
    refine Integrable.of_bound
      (hm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable B ?_
    filter_upwards [hv] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg (hn t))]
    exact hb t ht
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_integral_swap (f := g) hp]
  refine (integral_mono_ae hp.integral_prod_left (integrable_const B) (hv.mono hb)).trans_eq ?_
  simp [integral_const,ν]

variable {ν : Ramp.Channel.State} {X : ℝ} {U J P : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag}

theorem panel_flow (hν : ResamplesWindow betaChi U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (Y : Panel) (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight)
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ i,
      (∫ p, more ν X U J (P \ J) D A (input X Y) 0 1 p t i ∂Magnetic.law ν X A) ≤ B) :
    cmi (Magnetic.localH ν X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) ≤
      Y.support.card * B := by
  let Q := P \ J
  let μ := Magnetic.law ν X A
  let F := fun t p i => more ν X U J Q D A (input X Y) 0 1 p t i
  let g : ℝ → Sample → ℝ := fun t p => ∑ i, F t p i
  have hq : Q ⊆ U := sdiff_subset.trans hp
  have hl (i) : DependsOn (input X Y i) (U : Set Site) := by
    intro σ τ h
    simp only [input,Ramp.Channel.signal,h _ (hy i.1.property)]
  have hm : Measurable (Function.uncurry g) := measurable_fun_sum _ fun i _ =>
    measurable_more ν X J hq D A (continuous_input X Y) 0 1 i
  have hn (t) (p) : 0 ≤ g t p := sum_nonneg fun _ _ => more_nonneg ..
  have hf (t) (i) (_ : i ∈ univ) : Integrable (fun p => F t p i) μ :=
    (more_integral X hν hj hq hd ha (continuous_input X Y) hl 0 1 t i).1
  have hi (t) : Integrable (g t) μ := integrable_finsetSum _ (hf t)
  have hg (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : (∫ p, g t p ∂μ) ≤ Y.support.card*2*B := by
    unfold g
    rw [integral_finsetSum _ (hf t)]
    refine (sum_le_sum (s := univ) fun i _ => hb t ht i).trans_eq ?_
    simp [sum_const,nsmul_eq_mul]
  have h := integrated μ g hm hn hi hg
  let E := fun p => increment (Magnetic.state ν X U J D A p)
    (Magnetic.angleLaw ν X U J D A p Q) (Magnetic.refined ν X U J D A p Q)
      (input X Y) 0 1
  have hE (p) : (∫ t in (0:ℝ)..1, g t p) = 2 * E p := by
    have e := Ramp.Shell.Fisher.identity (Magnetic.state ν X U J D A p)
      (Magnetic.angleLaw ν X U J D A p Q) (Magnetic.refined ν X U J D A p Q)
      (Magnetic.refined_measurable ..) (continuous_input X Y) le_rfl
      (show (0 : (↥Y.support × Fin 2) → ℝ) ≤ 1 from fun _ => zero_le_one)
      (Magnetic.mixture ν X D A p hq).symm
    simpa only [Pi.one_apply,one_mul,g,F,E,more] using e
  simp_rw [hE] at h
  rw [integral_const_mul] at h
  rw [(cmi_increment X Y hν hj hp hd ha hy he).2]
  change (∫ p, E p ∂μ) ≤ _
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
