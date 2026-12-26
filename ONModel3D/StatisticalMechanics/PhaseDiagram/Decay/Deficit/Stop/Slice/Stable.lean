module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Estimate

/-! The bounded column on the kept protocol, with all terminal prices, including the
exceptional steps, accounted for. The low terms retain the rate of observation. -/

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

variable {act : ℕ → Record K → Prop} {α q ε₀ C₀ z : ℝ}

omit [Fintype I] in
theorem initial (hv : 0 < v) (hvy : v ≤ y) (U : Mark R)
    (hw : Joint.Warm (h.walk hq) (scaled i j ν R _) P.site (fun x => (x.val 0).toNat)
      m J L R A v δ z (Mark.label s w)) (ξ : Record K) :
    ‖(B).path (One.weight P.site m J
      (slabScale s w R hA (le_trans (by decide : (1:ℕ) ≤ 2) hL) hy) (U.label s w)) 0 ξ‖ ≤
      (U.elim 2 fun _ => 0) + z * U.size^δ := by
  let Λ := slabScale s w R hA (le_trans (by decide : (1:ℕ) ≤ 2) hL) hv
  exact ((B).start_le Λ hy hvy (U.label s w) ξ).trans (hw ξ U)

/-- The price of the low terms for a single bounded observable. -/
def Slow (α ε : ℝ) : Prop :=
  ∃ a : Record K → ℝ, (B).LowCost M none a ∧ (∀ ξ, ε ≤ a ξ^2) ∧
    ∀ ξ, a ξ ≤ α * (1 + (B).pulse (One.weight P.site m J
      (slabScale s w R hA (le_trans (by decide : (1:ℕ) ≤ 2) hL) hy) none) ξ)

theorem stable (hR : 0 < R) (hw : w ≤ 1) (hv : 0 < v) (hvy : v ≤ y)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hcheap : Cheap L A d D ε)
    (hfe : ∀ ξ, ∀ l < S.time ξ, Fence 𝒯 h hq D v l ξ)
    (hY' : 1 ≤ unit i j ν R) (hsmall : Small R J L m d y δ ε)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hstart : Joint.Warm (h.walk hq) (scaled i j ν R _) P.site (fun x => (x.val 0).toNat)
      m J L R A v δ z (Mark.label s w)) (hz : z ≤ 1)
    (htime : ∀ ξ, S.time ξ = Schatten.clock act K ξ) (hb : One.Bound ε₀ C₀)
    (hq₀ : 0 ≤ q) (hq₁ : q ≤ ε₀) (hstrength : One.Column.strength y τ ≤ q)
    (hα : 200*α^2 ≤ q)
    (hl : ∀ F : SpinConfiguration N → ℝ, ∀ hF : Walk.Tame ν.toMeasure F,
      ∀ hf, Slow S hN hij hY hF hf hA hL hy hJ ht hm hs hc α ε) :
    Joint.StableColumn S act (scaled i j ν R _) P.site (fun x => (x.val 0).toNat)
      m J L R A y (C₀*q) := by
  intro F hF hf
  obtain ⟨a,hcost,ha,ha'⟩ := hl F hF hf
  have h₀ := meter S hN hij hY hF hf hA hL hy hJ ht hm hs hc hR hw hv hvy hδ hδ' hcheap hfe hY'
    hsmall hτ hτ' none a (by simpa [Mark.size] using ha) hcost
  have h₁ := hb.halted htime h₀ hq₀ hq₁ hstrength hα (fun ξ =>
    (initial S hN hij hY hF hf hA hL hy hv hvy none hstart ξ).trans
      (by simp only [Option.elim,Mark.size,Real.one_rpow,mul_one]; linarith)) ha'
  simp only [Mark.label,Option.map_none,One.weight_none] at h₁
  exact h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
