module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Slice.Row
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Observe

/-! Every selected column on the kept protocol pays the same deterministic terminal
price, before applying a bound on its low insertions. -/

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

theorem tested (hR : 0 < R) (hw : w ≤ 1) (hv : 0 < v) (hvy : v ≤ y)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hcheap : Cheap L A d D ε)
    (hfe : ∀ ξ, ∀ l < S.time ξ, Fence 𝒯 h hq D v l ξ)
    (U : Mark R) (a : Record K → ℝ) (ha : ∀ ξ, ε * U.size^(2*δ) ≤ a ξ^2) :
    (B).Tested M (U.label s w) a := by
  obtain ⟨t,u,hu,hu',hu₁,hU⟩ := U.within hR s w
  have hu₀ : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hl : 1 ≤ L := (by decide : 1 ≤ 2).trans hL
  intro ξ
  refine ⟨charge 𝒯 d D u,charge_nonneg hl hu₀,
    (charge_le step hR hA ht hm hc hL hu₀).trans
      ((hcheap J R U u hu₀ hu₁ δ hδ hδ').trans (ha ξ)),?_⟩
  intro i' k hk hk' hk''
  let Λ := slabScale s w R hA hl hy
  refine (projection B m J Λ (U.label s w) (select 𝒯 i') (mem_Icc.mp i'.1.property).2
    (fun _ hx => hx.1) hk' (ordered 𝒯 i').2 ξ).trans ?_
  have hp := paid (t := t) (tame_scaled hN hij _ _) hF hf (S.mass_ne hk''.le)
    (hfe ξ k hk'') hu hu'
  have hread : (B).read k ξ = (h.walk hq).single (scaled i j ν R _) F k ξ := by
    rw [One.Column.read,min_eq_left hk''.le]
    rfl
  rw [hread]
  exact row_le hv hvy hw hu₀ hU hl hc hp i' hk hk'

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Slice
end
