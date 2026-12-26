module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Small

/-! Combining the deterministic cuts and the simultaneous screening with the low-insertion
estimates, for both marked and unmarked columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice

open MeasureTheory Finset Endpoint Report
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L J K m r : ℕ} {A s w Y τ γ C c v d e : ℝ} {I : Type} [Fintype I]

variable {P : Protocol ↥(slab s w R) K} {step : ↥(slab s w R) × Fin m ≃ Fin K}
  {𝒯 : Test i j ν R L J A P I}

open Ladder (Walk)
open Ladder.Walk (Entry)
open Joint (Fence roof Mark)

variable {D u : ℝ} {t : ℤ} {k : ℕ}
variable {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {h : Keeping P (signal i j _) 𝒯.pass g} {hq : Regular (signal i j _) ν.toMeasure}
  {F : SpinConfiguration N → ℝ} {δ ε y : ℝ}
  (S : Ladder.Low.Stop (h.walk hq))
  (hN : 2 ≤ N.val) (hij : i ≠ j) (hY : 0 < unit i j ν R)
  (hF : Walk.Tame ν.toMeasure F) (hf : ∀ ω, |F ω| ≤ 1)
  (hA : 0 ≤ A) (hL : 2 ≤ L) (hy : 0 < y)
  (hJ : L ≤ J) (ht : J = lastOrder A R) (hm : 2*J ≤ m)
  (hs : Faces P (signal i j _) ν.toMeasure step R (unit i j ν R) τ γ c C)
  (hc : Joint.Cover 𝒯 d e)

local notation "B" => One.observe h hq S hN hij hY hF hf
local notation "M" => panel hA (le_trans (by decide : (1:ℕ) ≤ 2) hL) hy hJ ht hm hs hc

theorem exceptional (hY' : 1 ≤ unit i j ν R) (hsmall : Small R J L m d y δ ε)
    (U : Mark R) (a : Record K → ℝ) (ha : ∀ ξ, ε * U.size^(2*δ) ≤ a ξ^2) :
    (B).Exceptional M a := by
  obtain ⟨C,hC,hm'⟩ := hsmall
  refine ⟨C,fun k ξ => ?_,fun ξ => ?_⟩
  · exact hC (h.walk hq) _ ξ hF hf (tame_scaled hN hij _ _) (One.scaled_le hN hij hY')
      (S.mass_ne (min_le_right k (S.time ξ)))
  · refine le_trans ?_ ((hm' U).trans (ha ξ))
    exact mul_le_mul (add_le_add (edge_count hc) le_rfl)
      (mul_le_mul_of_nonneg_right
        (total_le (s := s) (w := w) A L R (fun x => (x.val 0).toNat) hy) (by positivity))
      One.Column.edgePrice_nonneg (by positivity)

theorem meter (hR : 0 < R) (hw : w ≤ 1) (hv : 0 < v) (hvy : v ≤ y)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hcheap : Cheap L A d D ε)
    (hfe : ∀ ξ, ∀ l < S.time ξ, Fence 𝒯 h hq D v l ξ)
    (hY' : 1 ≤ unit i j ν R) (hsmall : Small R J L m d y δ ε)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (U : Mark R) (a : Record K → ℝ) (ha : ∀ ξ, ε * U.size^(2*δ) ≤ a ξ^2)
    (hl : (B).LowCost M (U.label s w) a) :
    (B).Meter M (U.label s w) τ (fun ξ => 10 * a ξ) :=
  One.Column.meter (fun x => (count_faces hs.site x).le) (by omega) hτ hτ'
    (One.rate_le hs hY) hl (exceptional S hN hij hY hF hf hA hL hy hJ ht hm hs hc
      hY' hsmall U a ha)
    (tested S hN hij hY hF hf hA hL hy hJ ht hm hs hc hR hw hv hvy hδ hδ' hcheap hfe U a ha)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
