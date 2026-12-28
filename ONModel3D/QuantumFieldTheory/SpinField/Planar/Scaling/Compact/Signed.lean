module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Density.Extension

/-! Extend the integral identity one slot at a time. Both summands
of a signed test can be chosen compactly supported and nonnegative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact

open Critical MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord integrate)
open Critical.Rotation (productTest productTest_apply moment_product)
open NonGaussian.LeeYang (compact_sub_nonneg_compact)
open Function (update update_self update_of_ne)

variable {μ : FieldLaw 2} {M : MomentFamily 2} {n : ℕ} {G : Config 2 n → ℝ}

private theorem product_sub (g : Fin n → RealTest) (i : Fin n) (u v : RealTest) (x : Config 2 n) :
    (∏ j, update g i (u - v) j (x j)) =
      (∏ j, update g i u j (x j)) - ∏ j, update g i v j (x j) := by
  have he (w : RealTest) : (∏ j, update g i w j (x j)) =
      w (x i) * ∏ j ∈ Finset.univ.erase i, g j (x j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he, he, he]
  exact sub_mul _ _ _

private theorem word_sub (hm : RepresentsMoments μ M) (l : Fin n → Fin 2)
    (g : Fin n → RealTest) (i : Fin n) (u v : RealTest) :
    RealWord μ l (update g i (u - v)) =
      RealWord μ l (update g i u) - RealWord μ l (update g i v) := by
  apply Complex.ofReal_injective
  unfold RealWord
  rw [Complex.ofReal_sub]
  simp_rw [← moment_product hm l]
  rw [← map_sub]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [sub_apply, productTest_apply, product_sub, Complex.ofReal_sub]

private theorem integrate_sub (hi : ∀ g : Fin n → RealTest,
    Integrable (fun x => G x * ∏ i, g i (x i)))
    (g : Fin n → RealTest) (i : Fin n) (u v : RealTest) :
    integrate G (update g i (u - v)) =
      integrate G (update g i u) - integrate G (update g i v) := by
  unfold integrate
  rw [← integral_sub (hi (update g i u)) (hi (update g i v))]
  exact integral_congr_ae (ae_of_all _ fun _ => by simp only [product_sub, mul_sub])

theorem integral_signed (hm : RepresentsMoments μ M) (l : Fin n → Fin 2)
    (hi : ∀ g : Fin n → RealTest, Integrable (fun x => G x * ∏ i, g i (x i)))
    (h : ∀ g : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(g i)) →
      (∀ i x, 0 ≤ g i x) → RealWord μ l g = integrate G g)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    RealWord μ l f = integrate G f := by
  have hs (s : Finset (Fin n)) (g : Fin n → RealTest) (hg : ∀ i, HasCompactSupport ⇑(g i))
      (hp : ∀ i ∉ s, ∀ x, 0 ≤ g i x) : RealWord μ l g = integrate G g := by
    induction s using Finset.induction_on generalizing g with
    | empty => exact h g hg (fun i => hp i (Finset.notMem_empty _))
    | @insert i s _ ih =>
      have step (w : RealTest) (hc : HasCompactSupport ⇑w) (hw : ∀ x, 0 ≤ w x) :
          RealWord μ l (update g i w) = integrate G (update g i w) := by
        apply ih
        · intro j
          by_cases hj : j = i
          · subst j
            rwa [update_self]
          rw [update_of_ne hj]
          exact hg j
        · intro j hj
          by_cases hji : j = i
          · subst j
            rwa [update_self]
          rw [update_of_ne hji]
          exact hp j (by simp [hji, hj])
      obtain ⟨u, v, hu, hv, hpu, hpv, he⟩ := compact_sub_nonneg_compact (g i) (hg i)
      have ht := word_sub hm l g i u v
      rwa [step u hu hpu, step v hv hpv, ← integrate_sub hi, ← he, Function.update_eq_self] at ht
  exact hs Finset.univ f hf (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
