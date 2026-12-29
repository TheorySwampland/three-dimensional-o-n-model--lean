module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact.Root
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Conditional prediction for one component of a local vector.
The size of the inner observable is measured under the actual row
law, before any exterior configuration is fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Relay
open Infrared.Panel.White

open LayerBridge.Exterior

local notation "Ω" => SpinConfiguration 2

structure Inside (b : Length.Band) (A : Finset Site) (G : Ω → SpinSpace 2)
    (i : Fin 2) (R : ℝ) : Prop where
  continuous : Continuous G
  covariant : Covariant G
  support : DependsOn (fun σ => G σ i) (A : Set Site)
  nonneg : 0 ≤ R
  bound : (∫ σ, (G σ i)^2 ∂(XY.freeState b).toMeasure) ≤ R^2

variable {b : Length.Band} {D A : Finset Site} {G : Ω → SpinSpace 2}
  {i : Fin 2} {R : ℝ} (hG : Inside b A G i R)

include hG

theorem Inside.component : Continuous (fun σ => G σ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hG.continuous

private theorem test :
    ∃ g : Pattern 2 A → ℝ, Continuous g ∧ (∀ σ, g (read A σ) = G σ i) ∧
      (∫ x, g x^2 ∂base (XY.freeState b) A) ≤ R^2 := by
  let g (x : Pattern 2 A) := G (fillRegion A XY.aligned x) i
  have hg : Continuous g := hG.component.comp (continuous_fill A XY.aligned)
  have he (σ : Ω) : g (read A σ) = G σ i :=
    hG.support (x := fillRegion A XY.aligned (read A σ)) (y := σ)
      fun x hx => by simp [fillRegion,LayerBridge.Exterior.read,show x ∈ A from hx]
  refine ⟨g,hg,he,?_⟩
  erw [base,integral_map (continuous_read _).measurable.aemeasurable
    (hg.pow 2).aestronglyMeasurable]
  simp only [Pi.pow_apply, he]
  exact hG.bound

private theorem prediction_aux {W H : ℝ} (hA : A ⊆ D)
    (hw : ∀ x j, |wire b (XY.freeState b) D A x j| ≤ W) (hW : W ≤ 1/16)
    (hs : ∀ σ j, |signal b (XY.freeState b) D A σ j| ≤ 1)
    (hH : 0 ≤ H)
    (he : (∫ σ, error b (XY.freeState b) D A (signal b (XY.freeState b) D A) σ
      ∂(XY.freeState b).toMeasure) ≤ H^2) :
    let ν := XY.freeState b
    |alignedMean b D G| ≤ W * R ∧
      (∫ σ, |(∫ τ, G τ i ∂(updateLaw b D σ).toMeasure) -
        alignedMean b D G * signal b ν D A σ i| ∂ν.toMeasure) ≤ 3 * H * R := by
  intro ν
  have hν := XY.freeState_free (Length.in_band b.property).1.le
  have hu := resamplesWindow_of_gibbs (free_isGibbs hν) A
  obtain ⟨g,hg,hread,hg2⟩ := test hG
  refine ⟨alignedMean_bound hν hA hG.continuous hG.covariant hg hread
    (fun x => hw x i) hg2 hG.nonneg,?_⟩
  let f (σ : Ω) := (∫ τ, G τ i ∂(updateLaw b D σ).toMeasure) -
    alignedMean b D G * signal b ν D A σ i
  let q (σ : Ω) := ∫ τ, (G τ i)^2 ∂(updateLaw b D σ).toMeasure
  let e := error b ν D A (signal b ν D A)
  have hf : Continuous f :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hG.component⟩ : C(Ω, ℝ))).comp (continuous_updateLaw 2 b D)).sub
      (continuous_const.mul (continuous_signal b ν D A i))
  have hq : Continuous q :=
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨_,hG.component.pow 2⟩ : C(Ω, ℝ))).comp (continuous_updateLaw 2 b D)
  have hqR : (∫ σ, q σ ∂ν.toMeasure) ≤ R^2 := by
    have h := integral_update_of_gibbs (free_isGibbs hν) D
      ((hG.component.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    exact h.symm.trans_le hG.bound
  have h₀ (σ : Ω) : 0 ≤ e σ := loss_nonneg _ _ _
  have h (σ : Ω) : |f σ|^2 ≤ e σ * (2 * q σ + 4 * R^2) := by
    let v := signal b ν D A σ
    have hr (x : Pattern 2 A) : model b ν D A v x ≤ 2 := by
      have hz : |model b ν D A v x - 1| ≤ 2 * W := model_bound hw (hs σ) x
      linarith only [(abs_le.mp hz).2,hW]
    have ht := loss_test_sq (μ := base ν A) (continuous_channel b ν D A σ)
      (continuous_model b ν D A v) hg (fun x => (channel_pos _ _ _ _ _ x).le)
      (fun x => (model_pos hw (hs σ) (by linarith only [hW]) x).le) hr
    erw [integral_channel hu hA σ hg, integral_channel hu hA σ (hg.pow 2),
      Contact.model_integral hν hA hG.continuous hG.covariant hg hread v] at ht
    simp only [Pi.pow_apply, hread] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hg2 (by norm_num : (0:ℝ) ≤ 4)))
      (h₀ σ))
  refine (integral_abs_le_root hf hq (continuous_error b ν D A (continuous_signal b ν D A))
    h h₀ (fun _ => integral_nonneg fun _ => sq_nonneg _) hG.nonneg hqR he).trans_eq ?_
  rw [Real.sqrt_sq hH]

omit hG in
theorem prediction :
    ∃ (L : ℕ) (K α : ℝ), 2 ≤ L ∧ 1 ≤ K ∧ 0 < α ∧
      ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
        (8:ℝ)*d*m b ≤ 1 →
        let ν := XY.freeState b
        let D := move o (box d)
        let A := move o (box l)
        ∀ (G : Ω → SpinSpace 2) (i : Fin 2) (R : ℝ), Inside b A G i R →
          |alignedMean b D G| ≤ K * (ratio b l d * R) ∧
          (∫ σ, |(∫ τ, G τ i ∂(updateLaw b D σ).toMeasure) -
            alignedMean b D G * signal b ν D A σ i| ∂ν.toMeasure) ≤
              K * (ratio b l d * R) * saving α l d := by
  obtain ⟨L,H,α,hL,hH,hα,h⟩ := rate
  obtain ⟨M,W,hM,hW,hw⟩ := Kernel.wires Current.bounded_twist
  refine ⟨max L M,max W (3*H),α,hL.trans (le_max_left _ _),
    hW.trans (le_max_left _ _),hα,?_⟩
  intro b o l d hl hld hm ν D A G i R hG
  have he := h b o l d hl ((Nat.mul_le_mul_right l (le_max_left _ _)).trans hld) hm
  obtain ⟨hp,hu,hs⟩ := hw b o l d hl ((Nat.mul_le_mul_right l (le_max_right _ _)).trans hld) hm
  have hd := (ratio_pos b l d).le
  have ht := saving_nonneg α l d
  have hA : A ⊆ D := cube_inside o
    ((Nat.le_mul_of_pos_left l (show 0 < max L M by omega)).trans hld)
  obtain ⟨ha,hb⟩ := prediction_aux hG hA hp hu hs
    (mul_nonneg (mul_nonneg (zero_le_one.trans hH) hd) ht) he
  have hr := mul_nonneg hd hG.nonneg
  constructor
  · rw [mul_div_assoc, mul_assoc] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  · refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right W (3*H)) hr) ht))
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
