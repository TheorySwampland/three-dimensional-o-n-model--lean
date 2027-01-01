module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Gate.Retain

/-! At the end of the exploration exchange the inner observations on the enlarged board. The extra spins in the first posterior are all outside the exchanged set. -/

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

set_option maxHeartbeats 850000 in
theorem trade (hν : IsFreeBoundaryState betaChi ν) (hk : B.Feeds K)
    (hn : Neutral P w ν K d) (hc : Closed Z s) (hw : Wall H Z s S Λ)
    (hg : Guard N s R) (hu : u.Outside S R) (hs : ∀ t, N.source t ∈ P)
    (hp : Pair H J (u.prior (.record f)) (.record f) a a s x y)
    (hb : ∀ b c, (Evidence.record f).same b c → Shared H s b c →
      (shrink B P).Cross S R b c)
    (hf : ∀ b v : Draw Λ (∀ i, A i), (Evidence.record f).same b v →
      (shrink B P).Cross S R b v → f (patch R b.2 v.2) = f b.2)
    (ha : ∀ b v : Draw Λ (∀ i, A i), (Evidence.record f).same b v →
      (shrink B P).Cross S R b v → c (patch R b.2 v.2) = c v.2)
    (he : ∀ b v, d.external (splice S R b v) = d.external b) :
    let d₀ := u.keep hk hn
    let D := u.prior (.record f)
    let F := Evidence.record f
    Frontier.Compare ((d₀.weight a).posterior (H.stage D s) x)
      ((d₀.weight a).posterior (H.stage F s) y) (c ∘ Prod.snd) 0 := by
  intro d₀ D F
  have h₀ (b v) (hx : (H.stage D s).same x b) (hy : (H.stage F s).same y v) :
      F.same b v :=
    ((u.more F).same (hp.left.trans ((H.prior _ _).same hx))).symm.trans
      (hp.right.trans ((H.prior _ _).same hy))
  have h₁ (b v) (hx : (H.stage D s).same x b) (hy : (H.stage F s).same y v) :=
    hb b v (h₀ b v hx hy) (shared hp hx hy)
  have h₂ (b v) (hx : (H.stage D s).same x b) (hy : (H.stage F s).same y v) :=
    hu.extend (h₁ b v hx hy)
  have h₃ : ∀ t, N.source t ∈ P ∪ u.cells := fun t => mem_union_left _ (hs t)
  have guard : Guard (Delete.station N h₃) s R := ⟨hg.first,hg.bulk⟩
  have clear (i : ↥Λ) (hi : i.val ∈ S) (hd : i.val ∈ D.pins) : False :=
    (mem_union.mp hd).elim (notMem_empty _) (disjoint_right.mp hu.pins hi)
  have align : Aligned D F x y S :=
    ⟨fun i hi => iff_of_false (clear i hi) (notMem_empty _),
      fun i hi hd => (clear i hi hd).elim⟩
  have fit : Fits (H.stage D s) (H.stage F s) x y S R (Delete.frozen K (P ∪ u.cells) a) :=
    ⟨hw.aligned hp align,hw.collar_matched hc hp,
      fun b v hx hy => guard.stage (h₂ b v hx hy) (shared hp hx hy) hx
        ⟨hf _ _ (h₀ b v hx hy) (h₁ b v hx hy),hu.keep _ _⟩,
      fun b v hx hy => guard.stage (h₂ b v hx hy).symm (shared hp hx hy).flip hy
        (hf _ _ (h₀ b v hx hy).symm (h₁ b v hx hy).symm),
      fun b v hx hy => ⟨(h₂ b v hx hy).rows (Delete.feeds hk),
        (h₂ b v hx hy).symm.rows (Delete.feeds hk)⟩⟩
  exact (fit.trade (a := c ∘ Prod.snd) hν (d₀.frozen_carries a) (d₀.frozen_carries a)
    (fun b v hx hy => (Delete.bias d d₀.priced).pair (h₂ b v hx hy) (he _ _) (he _ _))
    (fun b v hx hy => ha _ _ (h₀ b v hx hy) (h₁ b v hx hy))).compare

end Scope

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
