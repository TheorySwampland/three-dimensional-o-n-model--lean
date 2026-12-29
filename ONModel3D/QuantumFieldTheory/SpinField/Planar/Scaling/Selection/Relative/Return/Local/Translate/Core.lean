module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.Ring

/-! A bounded Lipschitz change of a test preserves every polynomial
layer moment. On each finite report, use the same change on the
finite conditional averages as a competitor for the projection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular error error_weight rapid_of_error)
open scoped ENNReal NNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

theorem regular_lipschitz (x : regular hk) {φ : ℝ → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) {M : ℝ} (hb : ∀ y, ‖φ y‖ ≤ M) :
    ∃ y : regular hk, ⇑y.val =ᵐ[q.toMeasure] φ ∘ ⇑x.val := by
  have hm : AEStronglyMeasurable (φ ∘ ⇑x.val) q.toMeasure :=
    hφ.continuous.comp_aestronglyMeasurable (Lp.memLp _).aestronglyMeasurable
  have hp (p : ℝ≥0∞) : MemLp (φ ∘ ⇑x.val) p q.toMeasure :=
    MemLp.of_bound hm M (.of_forall fun z => hb (x.val z))
  let y : Hilbert q := (hp 2).toLp _
  have hy : ⇑y =ᵐ[q.toMeasure] φ ∘ ⇑x.val := MemLp.coeFn_toLp (hp 2)
  have he (n : ℕ) : ‖error hk n y‖ ≤ (L:ℝ) * ‖error hk n x.val‖ := by
    let S := cubes.box n
    let a := fun i => (source hk).average S i x.val
    let u := (source hk).localize S x.val
    let z := (Hilbert.tests q).expand S (φ ∘ a)
    have hu : u = (Hilbert.tests q).expand S a := (source hk).localize_apply _ _
    have h₁ : ⇑u =ᵐ[q.toMeasure] a ∘ S.restrict := hu ▸ Terminal.evaluate_word q S a
    have h₂ : ⇑z =ᵐ[q.toMeasure] (φ ∘ a) ∘ S.restrict :=
      Terminal.evaluate_word q S (φ ∘ a)
    have hbest : ‖error hk n y‖ ≤ ‖y-z‖ := by
      rw [LocalTest.error,Sample.localize_apply]
      exact (source hk).best S (φ ∘ a) y
    refine hbest.trans ?_
    change ‖y-z‖ ≤ (L:ℝ) * ‖x.val-u‖
    rw [← norm_smul_of_nonneg L.coe_nonneg]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hy,h₁,h₂,Lp.coeFn_sub y z,Lp.coeFn_sub x.val u,
      Lp.coeFn_smul (L:ℝ) (x.val-u)] with ω hω hᵤ h_z h₄ h₅ h₆
    rw [h₄,h₆,Pi.smul_apply,h₅,Pi.sub_apply,Pi.sub_apply,hω,hᵤ,h_z,
      smul_eq_mul,norm_mul,Real.norm_of_nonneg L.coe_nonneg]
    simpa only [Function.comp_apply,dist_eq_norm] using hφ.dist_le_mul (x.val ω) (a (S.restrict ω))
  have hr := rapid_of_error hk y fun k => by
    let w : LocalTest.rapid hk := ⟨x.val,x.property.1⟩
    refine ⟨(L:ℝ) * ‖LocalTest.pack hk k w‖,mul_nonneg L.coe_nonneg (norm_nonneg _),fun n => ?_⟩
    calc
      _ ≤ Orbit.weight k n * ((L:ℝ) * ‖error hk n x.val‖) :=
        mul_le_mul_of_nonneg_left (he n) (zero_le_one.trans (weight_one ..))
      _ = (L:ℝ) * (Orbit.weight k n * ‖error hk n x.val‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (error_weight w k n) L.coe_nonneg
  exact ⟨⟨y,hr,fun p => (hp p).ae_eq hy.symm⟩,hy⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
