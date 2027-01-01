module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Trade

/-! The terminal comparison transfers from the frozen weight back to the original posteriors, including all earlier raw pins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Frontier (Bounded Ordered)
open Raw (Draw Evidence Panel Pair Weight)
open Raw.Exchange (Access patch Aligned splice Fits Carries)
open Delete (Knows Neutral shrink)
open Shield.Tree (Balls)
open March (Zone Closed)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R P : Finset I}
    {i j : I} {B : Board Λ A} {x y z : Draw Λ (∀ i, A i)}
    {D F : Evidence (∀ i, A i)}

variable [Fintype I] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {K : Ordered I A (Pattern 2 Λ)}
    {w : Weight Λ (∀ i, A i)} {d : Bias B} {u : Scope B}

variable {T E : Type} [Fintype T] [MetricSpace E] {G : Balls T E}
    {Z : Zone G} {s : Sweep.State T} {H : Panel T (∀ i, A i)} {N : Station B H}
    {a : Draw Λ (∀ i, A i)} {J : T → Draw Λ (∀ i, A i) → ℝ}
    {Y C : Type} {f : (∀ i, A i) → Y} {c : (∀ i, A i) → C}

namespace Scope

set_option maxHeartbeats 900000 in
theorem unfreeze (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (hn : Neutral P w ν K d) (hc : Closed Z s) (hw : Wall H Z s S Λ)
    (hg : Guard N s R) (hu : u.Outside S R) (hs : ∀ t, N.source t ∈ P)
    (hp : Pair H J (u.prior (.record f)) (.record f) a a s x y)
    (hb : ∀ b c, (Evidence.record f).same b c → Shared H s b c →
      (shrink B P).Cross S R b c)
    (hf : ∀ b v : Draw Λ (∀ i, A i), (Evidence.record f).same b v →
      (shrink B P).Cross S R b v → f (patch R b.2 v.2) = f b.2)
    (ha : ∀ b v : Draw Λ (∀ i, A i), (Evidence.record f).same b v →
      (shrink B P).Cross S R b v → c (patch R b.2 v.2) = c v.2)
    (he : ∀ b v, d.external (splice S R b v) = d.external b)
    (h₁ : ∀ i, Knows P (H.one i)) (h₂ : ∀ i, Knows P (H.all i))
    (hF : Knows P (.record f)) (hC : Knows P (.record c)) :
    Frontier.Compare (w.posterior (H.stage (u.prior (.record f)) s) x)
      (w.posterior (H.stage (.record f) s) y) (c ∘ Prod.snd) 0 := by
  let d₀ := u.keep hk hn
  have ht := trade hν hk hn hc hw hg hu hs hp hb hf ha he
  have h₃ (i) := u.retain (h₁ i)
  have h₄ (i) := u.retain (h₂ i)
  intro t ht' hr
  have hm : Delete.Local (P ∪ u.cells) t :=
    fun η u' v' hv => hr (η,u') (η,v') (Eq.symm ((u.retain hC) _ _ hv))
  rw [d₀.same (Delete.stage (u.prior_knows hF) h₃ h₄) ht' hm a,
      d₀.same (Delete.stage (u.retain hF) h₃ h₄) ht' hm a]
  exact ht t ht' hr

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
