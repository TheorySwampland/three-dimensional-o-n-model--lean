module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Arity

/-! Read one sine at a time. Absolute convergence at each step
avoids a uniform convergence assumption on the number of cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

namespace Expansion

open MeasureTheory Finset Reference.Observation
open Stress.Shear.Net.Law (memLp_product memLp_power)
open scoped Classical
variable {J : Type} [Fintype J] {μ : FieldLaw 2}
  (f : J → SpinTest 2) (e : J → ℝ)

open Function
variable {A : Type} (L : (J → A) → ℝ) (v : J → A) (u : J → ℕ → A)

def Sums := ∀ (Y : J → A) (i : J),
  HasSum (fun k : ℕ => Column.multiplier (e i) k / k.factorial * L (update Y i (u i k)))
    (L (update Y i (v i)))

theorem series (hm : FirstZero.RegularLaw μ) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (he : ∀ i, 0 < e i) (hs : Sums e L v u)
    (hu : ∀ k : J → ℕ, L (fun i => u i (k i)) = mixedMoment μ (f ∘ source k)) :
    L v = ∫ ω, ∏ i, sine (e i) (ω (f i)) ∂μ.toMeasure := by
  let W (S : Finset J) (k : J → ℕ) (i : J) := if i ∈ S then v i else u i (k i)
  have h (S : Finset J) (k : J → ℕ) : L (W S k) =
      ∫ ω, ∏ i, partialWord f e S k i ω ∂μ.toMeasure := by
    induction S using Finset.induction_on generalizing k with
    | empty => simpa [W,partialWord,mixed] using hu k
    | @insert i S hi ih =>
      let Z := fun ω => ∏ j ∈ univ.erase i, partialWord f e S k j ω
      have hw : W (insert i S) k = update (W S k) i (v i) := by
        funext j
        by_cases hj : j = i <;> simp [W,hj]
      have hz (ω : Field 2) :
          (∏ j, partialWord f e (insert i S) k j ω) = sine (e i) (ω (f i)) * Z ω := by
        rw [← mul_prod_erase _ _ (mem_univ i)]
        refine congrArg₂ _ (by simp [partialWord]) (prod_congr rfl ?_)
        exact fun j hj => by simp [partialWord,(mem_erase.mp hj).1]
      rw [hw]
      simp_rw [hz]
      refine (hs (W S k) i).unique ((Column.sine_moment hm
        (outside f e hm S k (univ.erase i)) (hf i) (he i)).congr_fun ?_)
      intro n
      have hh : update (W S k) i (u i n) = W S (update k i n) := by
        funext j
        by_cases hj : j = i <;> simp [W,hj,hi]
      rw [hh,ih]
      refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun ω => ?_))
      rw [← mul_prod_erase _ _ (mem_univ i)]
      refine congrArg₂ _ (by simp [partialWord,hi]) (prod_congr rfl ?_)
      exact fun j hj => by simp [partialWord,(mem_erase.mp hj).1]
  simpa [W,partialWord] using h univ (fun _ => 0)

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
