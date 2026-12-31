module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Sewn

/-! At the terminal step only, integrate out the layers above the
observation. The original posterior is retained everywhere else,
including every earlier branch and its hit probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Raw (Evidence Weight Draw pin density)
open Raw.Exchange (Carries)
open Frontier (Bounded Ordered)
open UniqueCFT.Report (Law)
open scoped ENNReal Classical

variable {I : Type} {A : I → Type} [Fintype I] [∀ i, Fintype (A i)]
    [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {Λ : Finset Site} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {K J : Ordered I A (Pattern 2 Λ)}
    {w v : Weight Λ (∀ i, A i)} {D : Evidence (∀ i, A i)}
    {x : Draw Λ (∀ i, A i)} {P : Finset I}
    {p f : Draw Λ (∀ i, A i) → ℝ}

namespace Delete

variable {B : Board Λ A} {d : Bias B}

open Raw (Panel Pair)
open Raw.Exchange (splice)
open Shield.Tree (Balls)
open Sweep (State)
open March (Zone Closed)

variable {T E : Type} {H : Panel T (∀ i, A i)} {N : Station B H}
    {s : State T} {R : Finset I} {S : Finset Site} {U V : Finset Site} {Q : Ports (∀ i, A i)}
    {Y C Y' : Type} {r : (∀ i, A i) → Y} {g : Y → Y'} {c : (∀ i, A i) → C}

def station (N : Station B H) (h : ∀ t, N.source t ∈ P) : Station (shrink B P) H where
  source := N.source
  single i _ _ he := N.single i _ _ ⟨inputs (h i) he.toInputs,he.atom⟩

variable [Fintype T]

omit [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)] in
theorem stage (hd : Knows P D) (h₁ : ∀ i, Knows P (H.one i)) (h₂ : ∀ i, Knows P (H.all i)) :
    Knows P (H.stage D s) := by
  intro u v he
  refine ⟨hd _ _ he,fun j => ?_⟩
  change (H.item j (s j)).code u v
  cases s j
  · rfl
  · exact h₁ _ _ _ he
  · exact h₁ _ _ _ he
  · exact h₂ _ _ _ he
  exact h₂ _ _ _ he

variable [MetricSpace E] {G : Balls T E} {Z : Zone G}
    {a y : Draw Λ (∀ i, A i)} {F : T → Draw Λ (∀ i, A i) → ℝ}

theorem discard (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (u : Neutral P w ν K d) (hc : Closed Z s)
    (hw : Wall H Z s S Λ) (h : Guard N s R)
    (hp : Pair H F (.record r) (.record (g ∘ r)) a a s x y)
    (ht : Q.Test U V r c g) (hr : Sewn (shrink B P) Q U V S R)
    (hb : ∀ u v : Draw Λ (∀ i, A i), g (r u.2) = g (r v.2) →
      Shared H s u v → (shrink B P).Cross S R u v)
    (he : ∀ u v, d.external (splice S R u v) = d.external u)
    (hn : ∀ t, N.source t ∈ P) (h₁ : ∀ i, Knows P (H.one i)) (h₂ : ∀ i, Knows P (H.all i))
    (hd : Knows P (.record r)) (ha : Knows P (.record c)) :
    Frontier.Compare (w.posterior (H.stage (.record r) s) x)
      (w.posterior (H.stage (.record (g ∘ r)) s) y) (c ∘ Prod.snd) 0 := by
  have hguard : Guard (station N hn) s R := ⟨h.first,h.bulk⟩
  have hh := sewn_end hν (feeds hk) (u.frozen_carries a) hc hw hguard hp ht hr hb he
  intro f hf hu
  have hlocal : Local P f :=
    fun η x y hxy => hu (η,x) (η,y) (Eq.symm (ha _ _ hxy))
  have hs : Knows P (.record (g ∘ r)) :=
    fun _ _ hxy => congrArg g (hd _ _ hxy)
  rw [u.same (stage hd h₁ h₂) hf hlocal a,u.same (stage hs h₁ h₂) hf hlocal a]
  exact hh f hf hu

end Delete

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
