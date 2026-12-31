module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Frequency
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product
import Mathlib.Data.Fintype.BigOperators

/-! Flatten an arbitrary choice of finite multiplicities to a
single moment. The variables left outside one sine expansion are
square integrable, uniformly in the order of replacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical
variable {J : Type} [Fintype J] {μ : FieldLaw 2}
  (f : J → SpinTest 2) (e : J → ℝ)

abbrev Copies (k : J → ℕ) := Σ i, Fin (k i)
abbrev count (k : J → ℕ) := Fintype.card (Copies k)
def source (k : J → ℕ) (l : Fin (count k)) : J :=
  ((Fintype.equivFin (Copies k)).symm l).1

theorem mixed (k : J → ℕ) :
    mixedMoment μ (f ∘ source k) =
      ∫ ω, ∏ i, (ω (f i))^(k i) ∂μ.toMeasure := by
  refine integral_congr_ae (.of_forall fun ω => ?_)
  have hu := (Fintype.equivFin (Copies k)).symm.prod_comp (fun z => ω (f z.1))
  simpa only [Function.comp_apply,source,count,Fintype.prod_sigma,Finset.prod_const,card_univ,Fintype.card_fin] using hu

def partialWord (S : Finset J) (k : J → ℕ) (i : J) (ω : Field 2) :=
  if i ∈ S then sine (e i) (ω (f i)) else (ω (f i))^(k i)

omit [Fintype J] in
theorem outside (hm : FirstZero.RegularLaw μ) (S : Finset J) (k : J → ℕ)
    (s : Finset J) :
    MemLp (fun ω => ∏ i ∈ s, partialWord f e S k i ω) 2 μ.toMeasure := by
  have h (i : J) (n : ℕ) :
      MemLp (fun ω => partialWord f e S k i ω ^ n) 2 μ.toMeasure := by
    by_cases hi : i ∈ S
    · have hc : Continuous (fun ω : Field 2 => sine (e i) (ω (f i))) := by
        have hu : Continuous (fun ω : Field 2 => ω (f i)) := continuous_eval_const _
        exact hu.mul (Real.continuous_sinc.comp (continuous_const.mul hu))
      simp only [partialWord,ite_eq_left hi]
      refine (memLp_power hm.products (f i) n).mono (hc.pow n).aestronglyMeasurable
        (.of_forall fun ω => ?_)
      rw [norm_pow,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (sine_le _ _) n
    simpa only [partialWord,ite_eq_right hi,← pow_mul] using memLp_power hm.products (f i) (k i*n)
  suffices he : ∀ n : ℕ,
      MemLp (fun ω => (∏ i ∈ s, partialWord f e S k i ω)^n) 2 μ.toMeasure by
    simpa only [pow_one] using he 1
  induction s using Finset.induction_on with
  | empty => exact fun n => by simp only [prod_empty]; exact memLp_const _
  | @insert i s hi ih =>
    intro n
    simp only [prod_insert hi,mul_pow]
    refine (memLp_two_iff_integrable_sq
      ((h i n).aestronglyMeasurable.mul (ih n).aestronglyMeasurable)).mpr ?_
    change Integrable (fun ω => (partialWord f e S k i ω ^ n *
      (∏ j ∈ s, partialWord f e S k j ω)^n)^2) μ.toMeasure
    simp only [mul_pow,← pow_mul]
    exact (h i (n*2)).integrable_mul (ih (n*2))

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
