module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Score
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Transfer a uniform full-angle estimate to the actual digit
labels and their retained rim. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Plane.Bridge (Config)
open Reveal (seen)
open Recovery.Relay.Label (decode)

variable {ν : ProbabilityMeasure Config} {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {a : Config → K → Fin (N+1)} {b : Config → K}
    {A B P Q : Finset Sweep.Site} {η d : ℝ}

theorem ramp_of_estimate (hν : IsFreeBoundaryState betaChi ν)
    (ha : A ⊆ P) (hb : B ⊆ Q) (hPQ : Disjoint P Q) (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ n in atTop, Estimate ν (seen P) (seen ↑(P \ A)) (seen ↑(Plane.layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν.toMeasure (seen P) b k x -
      decode N (a x k)| ∂ν.toMeasure) ≤ η) :
    ramp ν A B P Q a d := by
  intro f hf
  have hscore := eventually_score (f := fun m => f m ∘ head A P m) b hm hf he hs
  filter_upwards [h,Plane.Limit.eventually_layer Q] with n hn hq
  filter_upwards [hscore,fixed_conditioning (A := A) hν hb hPQ hq he] with m hm hf
  exact (hn.digit (measurable_head A P m) (measurable_rest B P Q n m)
    (measurable_head_seen ha m) (measurable_rest_seen m hq hPQ hb)
    (f m) (Label.tag (f m)) hm (hf (f m))).trans hd

open Recovery.Plane (ProjectionTransport)
open Recovery.Separation.Transfer (Square)
open Recovery.Relay.Label (mark)

variable {Ξ E : Type*} {J : MeasurableSpace E} [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {μ : @Measure E e} [IsFiniteMeasure μ]
    {π : ℕ → Ξ → Config} {G : Ξ → E} {U V P₀ Q₀ : ℕ → Finset Sweep.Site}
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {u : E → K} {v : ℕ → Config → K}

/-- A transported finite signal on the whole face gives a finite
strong face label and an eventual bound on its digit redraw. -/
theorem face_control (hν : IsFreeBoundaryState betaChi ν)
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ)
    (ht : ProjectionTransport ρ ν.toMeasure μ π G (fun i => seen (P₀ i)) J)
    (hrep : Represented ρ ν.toMeasure μ π G J)
    (hu : Measurable u) (hv : ∀ i, Measurable (v i))
    (hmark : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    (hg : ∀ᶠ i in atTop, U i ⊆ P₀ i ∧ V i ⊆ Q₀ i ∧ Disjoint (P₀ i) (Q₀ i))
    (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop,
      Estimate ν (seen (P₀ i)) (seen ↑(P₀ i \ U i)) (seen ↑(Plane.layer n \ P₀ i)) (v i) η) :
    FaceBound ρ ν π G U V P₀ Q₀ d := by
  obtain ⟨N,a,f,ha,hf,hS,herr⟩ := score hπ hG ht hrep hu hv hmark he
  refine ⟨K → Fin (N+1),inferInstance,inferInstance,a,f,ha,hf,hS,?_⟩
  filter_upwards [hg,h,herr] with i hi h₁ h₂
  exact ramp_of_estimate hν hi.1 hi.2.1 hi.2.2 he hd h₁
    (measurable_to_countable' fun j => Reveal.seen_le _ _ (hf i j)) h₂

/-- A transported finite signal on the ring gives an eventual bound
on the ring redraw with a fixed finite label space. -/
theorem ring_control (hπ : ∀ n, MeasurePreserving (π n) ρ ν.toMeasure) (hG : MeasurePreserving G ρ μ)
    (ht : ProjectionTransport ρ ν.toMeasure μ π G (fun i => seen ↑(P₀ i \ U i)) J)
    (hrep : Represented ρ ν.toMeasure μ π G J)
    (hu : Measurable u) (hv : ∀ i, Measurable (v i))
    (hmark : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ i in atTop,
      Estimate ν (seen ↑(P₀ i \ U i)) ⊥ (seen ↑(Q₀ i \ V i)) (v i) η) :
    RingBound ν U V P₀ Q₀ d := by
  obtain ⟨N,_,f,_,hf,_,herr⟩ := score hπ hG ht hrep hu hv hmark he
  refine ⟨K → Fin (N+1),inferInstance,inferInstance,f,hf,?_⟩
  filter_upwards [h,herr] with i h₁ h₂
  exact bank_of_estimate he hd h₁ (measurable_to_countable' fun j => Reveal.seen_le _ _ (hf i j)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
