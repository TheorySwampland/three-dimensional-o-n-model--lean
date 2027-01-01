module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Result
import Mathlib.Tactic.Linarith

/-! Keep the actual crossing witness in the sparse estimate, so the
high pool can be priced on its own coarse walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw

open MeasureTheory StatisticalMechanics
open Frontier (Layout Batch Children Bounded)
open Shield.Tree (Grid Balls Density arity expense)
open Ledger (Register Stamp)
open March (Zone Band)
open scoped Classical

variable {T E W U : Type} [Fintype T] [MetricSpace E] {B : Balls T E} {G : Grid E}
    {Z : Zone B} {L : Layout T} {m n h : ℕ} {M D ρ α θ q R r l ε : ℝ}
    [DecidableEq U] {H : ℕ → Stamp E U}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {Λ : Finset Site} {P : Panel T W} {V : T → Probe Λ W} {w v : Weight Λ W}
    {C : T → Finset (Finset T)} {i : T}

variable [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)]
    [IsProbabilityMeasure w.law] [IsProbabilityMeasure v.law]


open Finset
open Frontier (moment slice alarm alarm_mean)
open Shield.Tree (roots)
variable {X : Ports W} {z : Site} {k j : ℕ}

omit [IsProbabilityMeasure v.law] in
theorem actual (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r))
    (hs : ∀ I, Batch L 0 I → h+1 ≤ I.card →
      (∃ u ∈ roots G B m (n+1) Z.z R r h, I ⊆ u.high) → moment w.law (hits V θ) I ≤ q^I.card)
    (ht : ∀ {A Y Z₁ : Type} [Fintype A] (f : W → Y) (a : W → A) (g : Y → Z₁),
      X.Test (Trace.window k z) (Trace.window j z) f a g →
      ∀ x, Screen Z L R l P V w (.record f) (.record (g ∘ f)) x x θ (a ∘ Prod.snd)) :
    Joining.Deep (marginal w) X z k j (6*expense G R r α h) := by
  let C := census c b hr (Batch L 0)
  let δ := expense G R r α h
  have hj : ∀ i, Bounded (hits V θ i) := fun i => (V i).bounded_hit θ
  have hp : (∫ x, alarm C.lists (hits V θ) x ∂w.law) ≤ δ := by
    refine (alarm_mean hj C.lists).trans ((sum_le_sum ?_).trans (C.sum c.rate))
    intro I hi
    obtain ⟨u,hu,⟨hi',he⟩,hb⟩ := Sweep.mem_choices.mp hi
    refine hs I hb ?_ ⟨u,hu,hi'⟩
    rw [he]
    exact Ledger.mass (G := G) (B := B) (m := m) (n := n+1)
      (z := Z.z) (R := R) (r := r) (h := h) hu b.radius
  intro A Y Z₁ _ f a g hf
  refine ((display w).cost hj (P := C.lists) (δ := δ) ?_).trans ?_
  · intro x hx'
    have hl {U : Type} (u : W → U) : IsProbabilityMeasure (slice w.law Prod.snd u (u x)) := by
      have hm := (display w).slice_one u hx'
      rw [integral_const,smul_eq_mul,mul_one] at hm
      exact ⟨(ENNReal.toReal_eq_one_iff _).mp hm⟩
    have : IsProbabilityMeasure (slice w.law Prod.snd f (f x)) := hl f
    have : IsProbabilityMeasure (slice w.law Prod.snd (g ∘ f) (g (f x))) := hl (g ∘ f)
    refine C.cross c.rate hj ?_
    obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure (StatisticalMechanics.reference 2 Λ)
    have he := (ht f a g hf (σ,x)).outer c b hr hg hx hj
    have h₁ := w.slice id f (σ,x)
    have h₂ := w.slice id (g ∘ f) (σ,x)
    simp only [Function.comp_id,id_eq,Function.id_comp] at h₁ h₂
    rw [h₁,h₂] at he
    exact he
  change _ ≤ 6*δ
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
