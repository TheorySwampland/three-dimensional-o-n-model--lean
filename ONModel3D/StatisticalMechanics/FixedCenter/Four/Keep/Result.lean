module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep.Finite

/-! Uniform comparison of the retained likelihood at a lifted position.
The original and modified samples need not have positive amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C δ : ℝ}

variable [Fintype V] [Fintype E] (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
  (x x' : World N V E m)

theorem density_record (Δ : ℝ) :
    density G.u G.v t n Δ (record G Δ x) = Likelihood.mass G Δ t n x := by
  have hk : terminal (record G Δ x) (record G Δ x) = G.k (G.path Δ x) true := by
    funext i
    rfl
  have hc : rate Δ (record G Δ x) = innerRate Δ (G.path Δ x) true := by
    funext a
    rfl
  rw [density, hk, hc]
  rfl

theorem bound (S : Finset (Side E)) (hS : S.card ≤ 12)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b)
    (hC : 1 ≤ C) (hsmall : b*C^8 ≤ 1/256)
    (hδ : 0 < δ) (hhalf : δ ≤ 1/2) (hbudget : δ*C^2 ≤ 1)
    (ha : ∀ i ∉ S, G.amp x.1 true i = G.amp x'.1 true i)
    (hr : ∀ i ∉ S, ∀ j : Fin m, ‖(G.path Δ x).2 (i,true) j‖ = ‖(G.path Δ x').2 (i,true) j‖)
    (hn : ∀ i ∈ S, (Arrow.total n i : ℝ) ≤ C^2)
    (hu : ∀ i ∈ S, G.amp x.1 true i ≤ C)
    (hu' : ∀ i ∈ S, G.amp x'.1 true i ≤ C)
    (he : ∀ i ∈ S, |G.amp x.1 true i - G.amp x'.1 true i| ≤ 16)
    (hl : ∀ i ∈ S, √(1-δ) * G.amp x.1 true i ≤ G.amp x'.1 true i)
    (hs : ∀ i ∈ S, ∀ j : Fin m, ‖(G.path Δ x).2 (i,true) j‖ ∈ Set.Icc (1/2:ℝ) 2)
    (hs' : ∀ i ∈ S, ∀ j : Fin m, ‖(G.path Δ x').2 (i,true) j‖ ∈ Set.Icc (1/2:ℝ) 2)
    (hd : ∀ i ∈ S, ∀ j : Fin m,
      |‖(G.path Δ x).2 (i,true) j‖ - ‖(G.path Δ x').2 (i,true) j‖| ≤ 16*b) :
    Likelihood.mass G Δ t n x ≤ A * Likelihood.mass G Δ t n x' := by
  have h : Scale m Δ b C δ := ⟨hΔ, hm, hC, hsmall, hδ, hhalf, hbudget⟩
  rw [← density_record G t n x Δ, ← density_record G t n x' Δ]
  refine retained G.u G.v t n h (record_valid G Δ x) (record_valid G Δ x') S hS ?_ ?_
  · exact fun i hi => ⟨hn i hi, hu i hi, hu' i hi, he i hi, hl i hi, hs i hi, hs' i hi, hd i hi⟩
  · exact fun i hi => congrArg₂ Row.mk (ha i hi) (funext (hr i hi))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Keep
end
