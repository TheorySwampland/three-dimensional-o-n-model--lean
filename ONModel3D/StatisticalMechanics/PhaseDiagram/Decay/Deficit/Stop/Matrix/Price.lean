module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Range

/-! Common cost for the intact group and its lower-order rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

/-- The same price works for all cells, all bands and all suborders. -/
structure Paid (D δ v : ℝ) (r : ℕ) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lower : 8 * Cap.normalize r v * Cap.Trial.baseSize r ≤ ρ
  full : ∀ {R : ℕ} (I : Mark R) (z : ℝ), 0 < z → z ≤ 4*I.size →
    √(roof D r z) ≤ ρ * I.size^δ

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {P : Protocol ↥(slab s w R) K} {ι : Type} {𝒯 : Test i j ν R L J A P ι}
    {g : ℕ → Record K → SpinConfiguration N → ℝ}

namespace Setup

variable {E : Setup 𝒯 g m v} {act : ℕ → Record K → Prop}
  {δ D z ρ : ℝ} {I : Mark R} {t : ℤ}

theorem Safe.suborder_of_current {δ₀ : ℝ} (h : E.Safe act δ₀ D) (hδ₀ : 0 < δ₀)
    (hδ₀' : δ₀ ≤ 1) (hδ' : δ ≤ 1/1000) (hA : 4+402/δ₀ ≤ A)
    (b : ι) (hi : Within (I.label s w) t z R) (hz : 1/R ≤ z) (hz' : z ≤ 1) (hz₀ : 0 < z)
    (hz₁ : z ≤ 4*I.size) (hp : Paid D δ v (𝒯.order b) ρ)
    {l q : ℕ} (hl : (𝒯.start b).val ≤ l) (hq : q ≤ (𝒯.stop b).val)
    (k : Fin K) (ξ : Record K) (hk : Schatten.live act k ξ) (h₁ : l ≤ k.val) (h₂ : k.val ≤ q) :
    Suborder P.site m v k (I.label s w) (h.segment b hi hz hz' hl hq).row (𝒯.order b)
      (E.board.G k ξ) ρ (I.size^δ) := by
  have he := E.passed hδ₀ hδ₀' hA b (h.half k ξ hk) (h.low k ξ hk)
    (h.fixed k ξ hk) (hl.trans h₁) (h₂.trans hq) t hz hz'
  have hf := full (h.segment b hi hz hz' hl hq) k ξ hk h₁ h₂
  exact he.suborder ((by decide : 4 ≤ 10).trans (E.first.trans (𝒯.range b).1)) (𝒯.range b).2
    (h.half k ξ hk) hz₀ hz₁ (by linarith) hi hp.lower (q := q+1) rfl
    (hf.trans (hp.full I z hz₀ hz₁))

theorem Safe.suborder (h : E.Safe act δ D) (hδ : 0 < δ) (hδ' : δ ≤ 1/1000) (hA : 4+402/δ ≤ A)
    (b : ι) (hi : Within (I.label s w) t z R) (hz : 1/R ≤ z) (hz' : z ≤ 1) (hz₀ : 0 < z)
    (hz₁ : z ≤ 4*I.size) (hp : Paid D δ v (𝒯.order b) ρ)
    {l q : ℕ} (hl : (𝒯.start b).val ≤ l) (hq : q ≤ (𝒯.stop b).val)
    (k : Fin K) (ξ : Record K) (hk : Schatten.live act k ξ) (h₁ : l ≤ k.val) (h₂ : k.val ≤ q) :
    Suborder P.site m v k (I.label s w) (h.segment b hi hz hz' hl hq).row (𝒯.order b)
      (E.board.G k ξ) ρ (I.size^δ) :=
  h.suborder_of_current hδ (by linarith) hδ' hA b hi hz hz' hz₀ hz₁ hp hl hq k ξ hk h₁ h₂

theorem Safe.covers (h : E.Safe act δ D) (a : Index 𝒯 m)
    (hi' : Within (I.label s w) t z R) (hz : 1/R ≤ z) (hz' : z ≤ 1)
    (hm : ∀ x, count P.site x K = m) :
    (h.segment a.1 hi' hz hz' (l := lo a) (q := hi a) (le_max_left _ _) (min_le_left _ _)).Covers
      (rows 𝒯 a.1) :=
  ⟨rfl,E.stay hm a⟩

end Setup

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
