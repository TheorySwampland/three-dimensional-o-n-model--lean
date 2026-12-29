module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Four angular records suffice for a uniform finite wave comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory UniqueCFT.Entropy
open Channel (Via)
open Plane (block layer)
open Plane.Bridge (Config)
open Reveal (seen)

variable {I J K L M N : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
    [DecidableEq L] [DecidableEq M] [DecidableEq N] [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] [Nonempty I] [Nonempty J] [Nonempty K]
    [Nonempty L] [Nonempty M] [Nonempty N] [MeasurableSpace K] [MeasurableSpace L]
    [MeasurableSingletonClass K] [MeasurableSingletonClass L]
    {A B P Q : Finset Sweep.Site} {ν : ProbabilityMeasure Config} {d : ℝ}

theorem angular (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hd' : 0 ≤ d)
    {a : Config → I} {b : Config → J} {p : Config → M} {q : Config → N}
    {c : Config → K} {e : Config → L}
    (hh : ramp ν A B P Q a d) (hi : ramp ν B A Q P b d)
    (hp : bank ν A B P Q p d) (hq : bank ν B A Q P q d)
    (hma : ∀ i, MeasurableSet[seen P] (a ⁻¹' {i}))
    (hmb : ∀ i, MeasurableSet[seen Q] (b ⁻¹' {i}))
    (hmp : ∀ i, MeasurableSet[seen ↑(P \ A)] (p ⁻¹' {i}))
    (hmq : ∀ i, MeasurableSet[seen ↑(Q \ B)] (q ⁻¹' {i}))
    (hmc : ∀ i, MeasurableSet[seen ↑(P \ A)] (c ⁻¹' {i}))
    (hme : ∀ i, MeasurableSet[seen ↑(Q \ B)] (e ⁻¹' {i}))
    (g : K × L → I × J → I × J → ℝ)
    (hg : (∑ i, ∑ j, ∫ x, |reading (seen (↑(A ∪ B) : Set Sweep.Site)ᶜ)
      (seen ↑((P \ A) ∪ (Q \ B))) ν.toMeasure (both a b i) (both a b j) x -
        g (c x,e x) i j| ∂ν.toMeasure) < d) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ m : ℕ in atTop,
      let D := block m (layer n)
      let μ := Plane.data ν
      Via (I × M × K) (J × N × L) (cost d)
        (Mutual.finiteJoint μ D (Plane.block_disjoint m (hd.mono ha hb)))
        (Mutual.finiteJoint μ D (Plane.block_disjoint m hd)) := by
  obtain ⟨a',h₁,h₁'⟩ := hh.choose ha hma
  obtain ⟨b',h₂,h₂'⟩ := hi.choose hb hmb
  obtain ⟨p',_,h₃⟩ := hp.choose hmp
  obtain ⟨q',_,h₄⟩ := hq.choose hmq
  obtain ⟨c',hc⟩ := approx_ring (ν := ν.toMeasure) hmc
  obtain ⟨e',he⟩ := approx_ring (ν := ν.toMeasure) hme
  let F (m : ℕ) := both (a' m ∘ head A P m) (b' m ∘ head B Q m)
  have hf : ∀ i, Recovery.Separation.Transfer.Square ν.toMeasure
      (fun m => F m i) (both a b i) :=
    square_both (P := fun m => a' m ∘ head A P m) (Q := fun m => b' m ∘ head B Q m) h₁ h₂
  have h := grids (F := F) (C := fun m => c' m ∘ rim A P m)
    (E := fun m => e' m ∘ rim B Q m) (A ∪ B) ((P \ A) ∪ (Q \ B)) hf
    (measurable_to_countable' fun i => Reveal.seen_le _ _ (hmc i))
    (measurable_to_countable' fun i => Reveal.seen_le _ _ (hme i)) hc he g hg
  filter_upwards [h,h₁',h₂',Plane.Limit.eventually_layer (P ∪ Q)] with n hn hn₁ hn₂ hD
  filter_upwards [hn,hn₁,hn₂,h₃,h₄] with m hm hm₁ hm₂ hm₃ hm₄
  exact step ha hb hd hd' n m hD (a' m) (b' m) (p' m) (q' m)
    (c' m) (e' m) g hm₁ hm₂ hm₃ hm₄ hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
