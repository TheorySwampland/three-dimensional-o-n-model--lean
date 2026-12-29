module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Root.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel

/-! Opening both report precisions preserves the full-price bound.
The resulting three-factor estimate is the input to the flow comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root.Charge

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open Equator.Window.Bridge (Channel miss)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem triple_bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (R : ℕ) {Λ J : Finset Site} {I L H : Type}
      [Fintype I] [Fintype L] [Fintype H] {E : ℝ}
      (D : Channel ↥Λ H) (A : Channel ↥Λ I) (B : Channel ↥Λ L)
      (F G : (↥Λ → Spin 2) → ℝ),
      (∀ i, move (A.atSite i).val (box (R+1)) ⊆ Λ) →
      (∀ j, move (B.atSite j).val (box (R+1)) ⊆ Λ) →
      (∀ i j, (R:ℝ)+1+R < dist (A.atSite i).val (B.atSite j).val) →
      (∀ z ∈ J, ∀ i, z ∉ move (A.atSite i).val (box R)) →
      (∀ z ∈ J, ∀ j, z ∉ move (B.atSite j).val (box R)) →
      Continuous F → Continuous G → (∀ σ, |F σ| ≤ 1) → (∀ σ, |G σ| ≤ 1) →
      (∀ i, DependsOn F {z : ↥Λ | z.val ∉ move (A.atSite i).val (box R)}) →
      (∀ j, DependsOn G {z : ↥Λ | z.val ∉ move (B.atSite j).val (box R)}) →
      (∀ k, 0 ≤ D.amp k) → (∀ k, 0 ≤ A.amp k) → (∀ k, 0 ≤ B.amp k) →
      (∀ k, ((D.join A).join B).price k ≤ E/boxSum ν R) →
      let a := K * Real.sqrt (1+|E|) * Equator.Window.Prediction.magnetic ν R
      let b := K * (1+|E|) * Equator.Window.Prediction.magnetic ν R * Equator.Window.Prediction.magnetic ν R
      Flow.tripleBound A B (freeGraph betaChi_pos.le Λ) (observedSites Λ J) D F G
        (fun i j => 4*a*a*b^(1-β) *
          (twoPoint ν ((B.atSite j).val-(A.atSite i).val) *
            miss ν J (A.atSite i).val (B.atSite j).val Λ)^β) := by
  obtain ⟨K,hK,h⟩ := Root.charge hν ht hβ hβ'
  refine ⟨K,hK,?_⟩
  intro R Λ J I L H _ _ _ E D A B F G hx hy hd hJx hJy hf hg hF hG hFo hGo hD hA hB hprice
  dsimp only
  intro t ht₀ u hu i j
  let P := D.join (A.scale (Real.sqrt t))
  let Q := B.scale (Real.sqrt u)
  have hPamp (ℓ : H ⊕ I) : 0 ≤ P.amp ℓ := by
    cases ℓ with
    | inl ℓ => exact hD ℓ
    | inr ℓ => exact mul_nonneg (Real.sqrt_nonneg _) (hA ℓ)
  have hQamp (ℓ : L) : 0 ≤ Q.amp ℓ := mul_nonneg (Real.sqrt_nonneg _) (hB ℓ)
  have hP (z : ↥Λ) : P.price z ≤ (D.join A).price z := by
    change (D.join (A.scale (Real.sqrt t))).price z ≤ _
    rw [Channel.price_join,Channel.price_join,Channel.price_scale,Real.sq_sqrt ht₀.1]
    exact add_le_add le_rfl (mul_le_of_le_one_left (Channel.price_nonneg A z) ht₀.2)
  have hQ (z : ↥Λ) : Q.price z ≤ B.price z := by
    change (B.scale (Real.sqrt u)).price z ≤ _
    rw [Channel.price_scale,Real.sq_sqrt hu.1]
    exact mul_le_of_le_one_left (Channel.price_nonneg B z) hu.2
  have hPprice (z : ↥Λ) : P.price z ≤ E/boxSum ν R :=
    (hP z).trans ((le_add_of_nonneg_right (Channel.price_nonneg B z)).trans
      (by simpa only [Channel.price_join] using hprice z))
  have hPQprice (z : ↥Λ) : (P.join Q).price z ≤ E/boxSum ν R := by
    rw [Channel.price_join]
    exact (add_le_add (hP z) (hQ z)).trans (by simpa only [Channel.price_join] using hprice z)
  have he := h R P Q (observedSites Λ J) (A.color i) (B.color j) (A.atSite i) (B.atSite j)
    F G (hx i) (hy j) (fun z hz =>
      ⟨hJx z.val ((mem_observedSites ..).mp hz) i,hJy z.val ((mem_observedSites ..).mp hz) j⟩)
    (hd i j) hf hg hF hG (hFo i) (hGo j) hPamp hQamp hPprice hPQprice
  dsimp only at he
  rw [avoiding_mass hν] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Root.Charge
end
