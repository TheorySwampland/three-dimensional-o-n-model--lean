module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw.Route

/-! Obtain the finite-record cost from the microscopic posteriors.
The renewals compare a raw exterior against an unconditioned sample
at the same fixed-depth history. The outer comparison uses the actual
long slice and its own shortened record. -/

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

theorem step (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D) (hm : March.Middle Z L H i r R h)
    (hc : Sweep.Price (2^m) θ D ρ q ε (expense G R r α h))
    (he : C i = (census c b hr (Children L i)).lists)
    (hu : L.level i ≤ L.last)
    (hw : (V i).ref.law = Frontier.reference L w.law v.law i)
    (hf : (∫ x, (V i).first x ∂(V i).ref.law) ≤ ε)
    {ex : Frontier.Exterior (Pattern 2 Λ × W)}
    (hb : Frontier.Boundary (survey V θ C) L w.law i ex ((V i).ref.posterior (V i).wall))
    (hs : ∀ x, Screen Z L R l P V (V i).ref (V i).full (V i).fixed x x θ (V i).read.view) :
    Frontier.Step (survey V θ C) L w.law v.law ε q (8/θ) i := by
  have : IsProbabilityMeasure (V i).ref.law := by
    rw [hw]
    unfold Frontier.reference
    split <;> infer_instance
  have hi := middle_probe V θ C i
  rw [hw] at hi hf
  have hj := fun i => (V i).bounded_hit θ
  exact (census c b hr (Children L i)).renew hc hj he
    ⟨hu,fun x y h => (V i).first_eq h,(V i).bounded_first,hf⟩
    (second_bounded V θ C hj i) (second_report V θ C i) hb hi
    (fun x => (hs x).inner c b hr hg hm hj)

def marginal (w : Weight Λ W) (u : W) :=
  (w.law.map Prod.snd).real {u}

omit [MeasurableSpace.CountableOrCountablyGenerated (Pattern 2 Λ × W) (Pattern 2 Λ × W)] in
theorem display (w : Weight Λ W) [IsProbabilityMeasure w.law] :
    Frontier.Display w.law Prod.snd (marginal w) := by
  refine ⟨fun s => measurable_snd (Set.toFinite s).measurableSet,?_⟩
  intro f
  rw [← integral_map measurable_snd.aemeasurable
    (measurable_of_finite f).aestronglyMeasurable,integral_fintype .of_finite]
  simp only [marginal,smul_eq_mul]

variable {X : Ports W} {z : Site} {k j N : ℕ} {A : ℝ}

theorem deep (c : Budget B G m M D ρ α θ q) (b : Band Z L m n h R r l)
    (hr : 0 ≤ R) (hg : Register H B L m D)
    (hx : (H 0).horizon ≤ (H 0).ratio * (((h+1:ℕ):ℝ)*r))
    (h₀ : Frontier.Reserve L w.law v.law q A N)
    (hd : Frontier.Deep (survey V θ C) L w.law v.law ε q)
    (ha : Frontier.Sparse (survey V θ C) L w.law v.law ε q)
    (hs : ∀ i, L.level i ≤ L.last →
      Frontier.Step (survey V θ C) L w.law v.law ε q (8/θ) i)
    (ht : ∀ {A Y Z₁ : Type} [Fintype A] (f : W → Y) (a : W → A) (g : Y → Z₁),
      X.Test (Trace.window k z) (Trace.window j z) f a g →
      ∀ x, Screen Z L R l P V w (.record f) (.record (g ∘ f)) x x θ (a ∘ Prod.snd)) :
    Joining.Deep (marginal w) X z k j (6*expense G R r α h) := by
  have hj := fun i => (V i).bounded_hit θ
  intro U₀ Y₀ Z₀ _ f₀ a₀ g₀ ht₀
  refine Shield.deep (X := W) (P := X) (m := k) (n := j) (i := z)
    (census c b hr (Batch L 0)) c.rate le_rfl h₀ hd hj ha hs (display w) ?_ f₀ a₀ g₀ ht₀
  intro A Y Z _ f a g htest x _
  obtain ⟨σ⟩ := nonempty_of_isProbabilityMeasure (StatisticalMechanics.reference 2 Λ)
  have he := (ht f a g htest (σ,x)).outer c b hr hg hx hj
  have h₁ := w.slice id f (σ,x)
  have h₂ := w.slice id (g ∘ f) (σ,x)
  simp only [Function.comp_id,id_eq,Function.id_comp] at h₁ h₂
  rw [h₁,h₂] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Raw
end
