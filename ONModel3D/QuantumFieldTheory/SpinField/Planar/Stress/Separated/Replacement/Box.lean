module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-!
# Simultaneous replacement from a product prediction bound

Expand each observation as its reference plus the residual. Every
non-reference term contains a vanishing prediction, while the other
predictions are bounded. No sign condition on a leading coefficient is
used in taking the finite sum.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped Topology

namespace Replacement

variable {n : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {x : ℕ → Fin n → Site} {p : ℕ → ℕ} {C L : ℝ}

private def term (X Y : Observable) (b : Bool) : Observable :=
  if b then X - Y else Y

private theorem bounded_term {X Y : Observable}
    (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (b : Bool) :
    IsBoundedObservable (term X Y b) := by
  cases b
  · exact hY
  · exact hX.sub hY

private theorem local_term {X Y : Observable} {r : ℕ}
    (hX : DependsOn X (box r : Set Site)) (hY : DependsOn Y (box r : Set Site)) (b : Bool) :
    DependsOn (term X Y b) (box r : Set Site) := by
  cases b
  · exact hY
  · intro σ τ h
    simp only [term, ite_true, Pi.sub_apply, hX h, hY h]

private theorem integral_expansion {X Y : Fin n → Observable} (x : Fin n → Site)
    (hX : ∀ i, IsBoundedObservable (X i)) (hY : ∀ i, IsBoundedObservable (Y i)) :
    (∫ σ, boxWord x X σ ∂ν.toMeasure) =
      ∑ b : Fin n → Bool, ∫ σ, boxWord x (fun i => term (X i) (Y i) (b i)) σ ∂ν.toMeasure := by
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    have he (i : Fin n) (τ : SpinConfiguration 2) :
        X i τ = ∑ b : Bool, term (X i) (Y i) b τ := by
      simp [term]
    simp only [boxWord, he, Fintype.prod_sum]
  · intro b _
    exact (IsBoundedObservable.prod
      (fun i σ => term (X i) (Y i) (b i) (translate (x i) σ))
      (fun i => (bounded_term (hX i) (hY i) (b i)).translate (x i))).integrable ν

private theorem tendsto_prediction_product {Z : ℕ → Fin n → Observable}
    (hb : ∀ j, ∃ M : ℝ, ∀ᶠ k in atTop, prediction (Z k j) (p k) ≤ M)
    (i : Fin n) (hi : Tendsto (fun k => prediction (Z k i) (p k)) atTop (𝓝 0)) :
    Tendsto (fun k => ∏ j, prediction (Z k j) (p k)) atTop (𝓝 0) := by
  choose M hM using hb
  have hl := hi.mul_const (∏ j ∈ Finset.univ.erase i, M j)
  rw [zero_mul] at hl
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    Finset.prod_nonneg fun _ _ => prediction_nonneg _ _) ?_ hl
  filter_upwards [eventually_all.mpr hM] with k hk
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_left
    (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg _ _) (fun j _ => hk j))
    (prediction_nonneg _ _)

/-- The comparison bound applies to all the expanded products at once.
The support assumptions are needed only eventually at the common radii. -/
theorem transfer {X Y : ℕ → Fin n → Observable}
    (hw : ∀ᶠ k in atTop, ∀ Z : Fin n → Observable, (∀ i, IsBoundedObservable (Z i)) →
      (∀ i, DependsOn (Z i) (box (p k) : Set Site)) →
        |∫ σ, boxWord (x k) Z σ ∂ν.toMeasure| ≤ C * ∏ i, prediction (Z i) (p k))
    (hX : ∀ k i, IsBoundedObservable (X k i)) (hY : ∀ k i, IsBoundedObservable (Y k i))
    (hsX : ∀ᶠ k in atTop, ∀ i, DependsOn (X k i) (box (p k) : Set Site))
    (hsY : ∀ᶠ k in atTop, ∀ i, DependsOn (Y k i) (box (p k) : Set Site))
    (hb : ∀ i, ∃ M : ℝ, ∀ᶠ k in atTop, prediction (Y k i) (p k) ≤ M)
    (he : ∀ i, Tendsto (fun k => prediction (X k i - Y k i) (p k)) atTop (𝓝 0))
    (ht : Tendsto (fun k => ∫ σ, boxWord (x k) (Y k) σ ∂ν.toMeasure) atTop (𝓝 L)) :
    Tendsto (fun k => ∫ σ, boxWord (x k) (X k) σ ∂ν.toMeasure) atTop (𝓝 L) := by
  let Z := fun (b : Fin n → Bool) k i => term (X k i) (Y k i) (b i)
  let g := fun b k => ∫ σ, boxWord (x k) (Z b k) σ ∂ν.toMeasure
  let o := fun _ : Fin n => false
  have hg (b : Fin n → Bool) : Tendsto (g b) atTop (𝓝 (if b = o then L else 0)) := by
    by_cases hbo : b = o
    · rw [ite_eq_left hbo, hbo]
      exact ht
    rw [ite_eq_right hbo]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hbo
    have hi' : b i = true := Bool.eq_true_of_not_eq_false hi
    have hi₀ : Tendsto (fun k => prediction (Z b k i) (p k)) atTop (𝓝 0) := by
      simpa only [Z, term, hi', ite_true] using he i
    have hb' (j : Fin n) : ∃ M : ℝ, ∀ᶠ k in atTop, prediction (Z b k j) (p k) ≤ M := by
      cases hj : b j with
      | false => simpa only [Z, term, hj, Bool.false_eq_true, ite_false] using hb j
      | true =>
        refine ⟨1, ?_⟩
        simpa only [Z, term, hj, ite_true] using (he j).eventually_le_const one_pos
    have hz := (tendsto_prediction_product (Z := Z b) hb' i hi₀).const_mul C
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [hw, hsX, hsY] with k hk h₁ h₂
    rw [Real.norm_eq_abs]
    exact hk (Z b k) (fun j => bounded_term (hX k j) (hY k j) (b j))
      (fun j => local_term (h₁ j) (h₂ j) (b j))
  have hsum := tendsto_finsetSum Finset.univ (fun b _ => hg b)
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  exact hsum.congr fun k => (integral_expansion (x k) (hX k) (hY k)).symm

end Replacement

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
