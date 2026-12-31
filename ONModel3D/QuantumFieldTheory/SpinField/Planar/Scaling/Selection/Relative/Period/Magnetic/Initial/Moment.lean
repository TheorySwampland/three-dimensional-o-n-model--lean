module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.View

/-! Mixed products of polynomial probes and bounded probability
readings can be used as the exterior observation in a further slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Critical
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_power)
open scoped Classical

variable {A ι : Type} [Fintype A] {q : ℝ}
    {μ : FieldLaw 2} {f g : Field 2 → ℝ}

def Moments (μ : FieldLaw 2) (f : Field 2 → ℝ) : Prop :=
  ∀ n : ℕ, MemLp (fun ω => f ω ^ n) 2 μ.toMeasure

theorem Moments.square (h : Moments μ f) : MemLp f 2 μ.toMeasure := by
  simpa only [pow_one] using h 1

theorem Moments.mul (hf : Moments μ f) (hg : Moments μ g) :
    Moments μ (fun ω => f ω * g ω) := by
  intro n
  simp only [mul_pow]
  have ha : AEStronglyMeasurable (fun ω => f ω ^ n * g ω ^ n) μ.toMeasure :=
    (hf n).aestronglyMeasurable.mul (hg n).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq ha).mpr ?_
  change Integrable (fun ω => (f ω ^ n * g ω ^ n)^2) μ.toMeasure
  simp only [mul_pow,← pow_mul]
  exact (hf (n*2)).integrable_mul (hg (n*2))

theorem Moments.prod (s : Finset ι) {X : ι → Field 2 → ℝ} (h : ∀ i, Moments μ (X i)) :
    Moments μ (fun ω => ∏ i ∈ s, X i ω) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fun _ => memLp_const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem Moments.view (hf : Moments μ f) {v : Field 2 → Field 2}
    (hv : MeasurePreserving v μ.toMeasure μ.toMeasure) :
    Moments μ (fun ω => f (v ω)) :=
  fun n => (hf n).comp_measurePreserving hv

theorem Polynomial.moments (hm : FirstZero.RegularLaw μ) (p : Polynomial q) :
    Moments μ p.value :=
  Moments.prod _ (X := fun i ω => ω (p.spin i)) (fun _ => memLp_power hm.products _)

theorem reader_moments (μ : FieldLaw 2) (T : Reader A) (a : A) :
    Moments μ (fun ω => (T.law ω).mass a) := by
  intro n
  refine MemLp.of_bound ((T.measurable a).pow_const n).aestronglyMeasurable 1
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (pow_nonneg ((T.law ω).positive a).le n)]
  exact pow_le_one₀ ((T.law ω).positive a).le ((T.law ω).le_one a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
