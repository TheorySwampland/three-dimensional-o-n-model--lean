module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform screening of the quantum layer after observing any
subset of its angles. Only the first patch lies in a fixed compact
region, where the two field bounds are required. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh

open Critical Critical.Interaction Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Plane (place layer)
open Equator.Prior.Volume (fold)
open UniqueCFT.Entropy.Partition (info)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ τ κ α A : ℝ} {a : ℕ → Spacing}

theorem screen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a) (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a j)) atTop (𝓝 Q))
    (hs : Scales Q Δ) (hc : Conformal (Magnetic.kernel Q) Δ) (c : Spacing)
    (hτ : τ < 1) (hκ : 0 < κ) (hα : 0 < α) (hA : 0 ≤ A) (k : ℕ) :
    let z := Collision.adjust c (probeUnit ν S p)
    ∀ᶠ M : ℝ in atTop, ∀ b : ℝ, M^(-τ) ≤ b → b ≤ 1 →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ f : ↥(box n) → ℝ,
      (∀ x, Cut.extend f (fold x) = Cut.extend f x) → 0 ≤ f →
      (∀ i : ↥(box n), (a j).val * ‖i.val‖ ≤ κ+b → f i ≤ A*M^(3-Δ)*dose z (a j)) →
      (∀ i : ↥(box n), (a j).val * ‖i.val‖ ≤ κ+b → α*M^(3-Δ)*dose z (a j) ≤ f i) →
      ∀ Z P B : Finset UniqueCFT.Entropy.Sweep.Site,
      Z ⊆ layer n → P ⊆ layer n \ Z → B ⊆ layer n \ Z →
      (∀ i ∈ P, (a j).val * ‖place i‖ ≤ κ) →
      (∀ i ∈ P, ∀ q ∈ B, b ≤ (a j).val * dist (place i) (place q)) →
      info (Quantum.record f) Z P B ≤ 1/(M*b)^k := by
  intro z
  filter_upwards [shrink hτ (show (1:ℝ) ≤ 4 by norm_num) k,
    pure hν hS hp ha hl hs hc c (show (1+τ)/2 < 1 by linarith)
      (show 0 < κ+1 by positivity) hα hA (k+1)] with M hm h b hb hb'
  obtain ⟨_,hb₀,hb₁,hb₂⟩ := hm b hb
  filter_upwards [h _ hb₁ (by linarith)] with j hj
  filter_upwards [hj] with n hn
  intro f hs' hf hu hl Z P B hz hP hB hk hg
  have haj : 0 < (a j).val := (a j).property
  let w := b/4/(a j).val
  let K := κ/(a j).val
  have h₁ : (a j).val*w = b/4 := mul_div_cancel₀ _ haj.ne'
  have h₂ : (a j).val*K = κ := mul_div_cancel₀ _ haj.ne'
  have h₃ := hn ⟨f,hs'⟩ (κ+b/2) (by linarith) hf
    (fun i hi => hu i (by linarith only [hi])) (fun i hi => hl i (by linarith only [hi,hb₀]))
  have h₄ {X : Finset UniqueCFT.Entropy.Sweep.Site}
      (h : ∀ i ∈ X, ‖place i‖ ≤ K + 2*w) : ∀ i ∈ X, (a j).val * ‖place i‖ ≤ κ+b/2 :=
    fun i hi => by linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (h i hi) haj.le]
  have h₅ {X Y : Finset UniqueCFT.Entropy.Sweep.Site}
      (h : ∀ i ∈ X, ∀ q ∈ Y, w ≤ dist (place i) (place q)) :
      ∀ i ∈ X, ∀ q ∈ Y, b/4 ≤ (a j).val * dist (place i) (place q) :=
    fun i hi q hq => (div_le_iff₀' haj).mp (h i hi q hq)
  have h₆ := Quantum.layer_bound (w := w) (K := K) (e := 1/(M*(b/4))^(k+1))
    (E := 1/(M*(b/4))^(k+1)) f (by unfold w; positivity) hz hP hB
    (fun i hi => (le_div_iff₀' haj).mpr (hk i hi)) (fun i hi q hq => by
      apply le_of_mul_le_mul_left _ haj
      linarith only [h₁,hg i hi q hq])
    (fun C D hC hD hi hd => (h₃ Z C D hz hC hD (h₄ hi) (h₅ hd)).1)
    (fun L hL X hX hi hd => (h₃ L X _ hL hX (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
      (h₄ hi) (h₅ hd)).2 (union_sdiff_of_subset (union_subset hL (hX.trans sdiff_subset))))
  exact h₆.trans (by linarith only [hb₂])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Mesh
