module

public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Lock
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! A single-site estimate conditional on all the other spins,
ising-ii/center.md, lines 37–44. The product decomposition follows
Critical.Charge.OneMarginal with an arbitrary finite index universe. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity

open MeasureTheory LeeYang

variable {I : Type*} [Fintype I] {N : ℕ+} {H : (I → Spin N) → ℝ}

private theorem split_integral_le [DecidableEq I] (i : I) {F G : (I → Spin N) → ℝ}
    (hF : Continuous F) (hG : Continuous G) (c : ℝ)
    (h : ∀ η : {k : I // k ≠ i} → Spin N,
      (∫ z, F ((Homeomorph.piSplitAt i (fun _ => Spin N)).symm (z,η)) ∂sphereLaw N) ≤
        c * ∫ z, G ((Homeomorph.piSplitAt i (fun _ => Spin N)).symm (z,η)) ∂sphereLaw N) :
    (∫ σ, F σ ∂prior I N) ≤ c * ∫ σ, G σ ∂prior I N := by
  let e := Homeomorph.piSplitAt i (fun _ => Spin N)
  let ρ := (sphereLaw N).prod (prior {k : I // k ≠ i} N)
  have hp : MeasurePreserving e.toMeasurableEquiv (prior I N) ρ := by
    have h₀ := measurePreserving_piEquivPiSubtypeProd (fun _ : I => sphereLaw N) (fun k => k = i)
    let _ : Fintype {k : I // k = i} := Subtype.fintype (fun k => k = i)
    have h₁ := measurePreserving_piUnique (fun _ : {k : I // k = i} => sphereLaw N)
    exact (h₁.prod (MeasurePreserving.id _)).comp h₀
  have hi {A : (I → Spin N) → ℝ} (hA : Continuous A) :
      Integrable (fun p => A (e.symm p)) ρ :=
    (hA.comp e.symm.continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he {A : (I → Spin N) → ℝ} (hA : Continuous A) :
      (∫ σ, A σ ∂prior I N) =
        ∫ η, ∫ z, A (e.symm (z,η)) ∂sphereLaw N ∂prior {k : I // k ≠ i} N :=
    ((hp.symm _).integral_comp' A).symm.trans (integral_prod_symm _ (hi hA))
  rw [he hF, he hG, ← integral_const_mul]
  exact integral_mono (hi hF).integral_prod_right ((hi hG).integral_prod_right.const_mul c) h

theorem mean_deviation (hH : Continuous H) (i : I) (j : Fin N) (M C : ℝ)
    (h : ∀ σ τ : I → Spin N, (∀ k, k ≠ i → σ k = τ k) →
      |(H σ - M * (σ i).val j) - (H τ - M * (τ i).val j)| ≤ C) :
    mean H (fun σ => deviation j (σ i)) ≤ Real.exp C * lock j M := by
  classical
  rw [mean, div_le_iff₀ (LeeYang.partition_pos hH)]
  refine split_integral_le i (((continuous_deviation j).comp (continuous_apply i)).mul hH.rexp)
    hH.rexp _ fun η => ?_
  let e := Homeomorph.piSplitAt i (fun _ => Spin N)
  let u (z : Spin N) := e.symm (z,η)
  have hx (z : Spin N) : u z i = z := congrArg Prod.fst (e.apply_symm_apply (z,η))
  have hy (z : Spin N) (k : I) (hk : k ≠ i) : u z k = η ⟨k,hk⟩ :=
    congrArg (fun p => p.2 ⟨k,hk⟩) (e.apply_symm_apply (z,η))
  let R (z : Spin N) := H (u z) - M * z.val j
  have hr : Continuous R := (hH.comp (e.symm.continuous.comp
    (continuous_id.prodMk continuous_const))).sub (continuous_const.mul
      ((EuclideanSpace.proj j).continuous.comp continuous_subtypeVal))
  have hb (x y : Spin N) : |R x - R y| ≤ C := by
    simpa only [hx, R] using h (u x) (u y) (fun k hk => (hy x k hk).trans (hy y k hk).symm)
  change (∫ z, deviation j (u z i) * Real.exp (H (u z)) ∂sphereLaw N) ≤
    Real.exp C * lock j M * ∫ z, Real.exp (H (u z)) ∂sphereLaw N
  simpa only [hx, R, add_sub_cancel] using lock_le j M C hr hb

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Capacity
end
