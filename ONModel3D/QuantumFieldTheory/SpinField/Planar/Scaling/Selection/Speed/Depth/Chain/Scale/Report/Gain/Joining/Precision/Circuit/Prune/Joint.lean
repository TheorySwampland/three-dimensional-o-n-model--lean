module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Weigh

/-! Extend a product estimate on sampled atoms one variable at a time, with no factor from the complementary slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Function (update update_self update_of_ne update_eq_self)
open scoped Classical

variable {I : Type} [DecidableEq I] {P : I → Type} [∀ i, MeasurableSpace (P i)]
    {Ω : Type} [MeasurableSpace Ω] {c : ℝ}

set_option maxHeartbeats 850000
variable (base : ∀ i, P i) (price : ∀ i, P i → ℝ)
    (hp : ∀ i z, 0 < price i z)
    (S : Finset I) (f : (∀ i, N (P i)) → ℝ)

def priced (x : ∀ i, P i) : ∀ i, N (P i) :=
  fun i => price i (x i) • N.dirac (x i)

include base hp in
theorem extend (hc : 0 ≤ c)
    (h₁ : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y)
    (h₂ : ∀ x i, i ∈ S → Tested (fun t => f (update x i t)))
    (h₃ : ∀ x, |f (priced price x)| ≤ c * ∏ i ∈ S, price i (x i))
    (y : ∀ i, N (P i)) : |f y| ≤ c * ∏ i ∈ S, ‖y i‖ := by
  have bound (R : Finset I) (hr : R ⊆ S) (z : ∀ i, N (P i)) (x : ∀ i, P i)
      (hx : ∀ i ∈ S \ R, z i = priced price x i) :
      |f z| ≤ (c * ∏ i ∈ S \ R, price i (x i)) * ∏ i ∈ R, ‖z i‖ := by
    induction R using Finset.induction_on generalizing z x with
    | empty =>
      rw [sdiff_empty] at hx ⊢
      rw [prod_empty,mul_one,h₁ z _ hx]
      exact h₃ x
    | @insert i R hi ih =>
      have he := hr (mem_insert_self i R)
      let T := S \ insert i R
      have hn : i ∉ T := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
      have hT : S \ R = insert i T := by
        ext j
        simp only [T,mem_sdiff,mem_insert]
        grind
      let d := (c * ∏ j ∈ T, price j (x j)) * ∏ j ∈ R, ‖z j‖
      have hd : 0 ≤ d := mul_nonneg
        (mul_nonneg hc (prod_nonneg fun j _ => (hp j _).le))
        (prod_nonneg fun _ _ => norm_nonneg _)
      have hy (a : P i) : |f (update z i (price i a • N.dirac a))| ≤ price i a * d := by
        have h := ih ((subset_insert i R).trans hr)
          (update z i (price i a • N.dirac a)) (update x i a) (by
            rw [hT]
            intro j hj
            rcases mem_insert.mp hj with h|h
            · subst j; simp only [priced,update_self]
            have hji : j ≠ i := fun e => hn (e ▸ h)
            simp only [priced,update_of_ne hji]
            exact hx j h)
        refine h.trans_eq ?_
        rw [hT,prod_insert hn,update_self,prod_congr rfl (show ∀ j ∈ T,
          price j (update x i a j) = price j (x j) from fun j hj => by
            rw [update_of_ne (show j ≠ i from fun e => hn (e ▸ hj))]),
          prod_congr rfl (show ∀ j ∈ R,
          ‖update z i (price i a • N.dirac a) j‖ = ‖z j‖ from fun j hj => by
            rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])]
        unfold d
        ring
      have h := weigh (h₂ z i he) hd (price i) (hp i) hy (z i)
      rw [update_eq_self] at h
      refine h.trans_eq ?_
      rw [prod_insert hi]
      unfold d T
      ring
  have h := bound S (Subset.refl _) y base (by simp)
  simpa only [show S \ S = ∅ by simp,prod_empty,mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune
end
