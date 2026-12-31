module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Condition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Digit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Convert full-angle thermal estimates to finite digit labels and
the retained true ring on each row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry

open Filter MeasureTheory StatisticalMechanics.PhaseDiagram UniqueCFT.Entropy
open Recovery.Separation.Transfer (Square)
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Label (tag)
open Equator.Contact.Outer.Entry (Estimate head ramp eventually_score measurable_head measurable_rest
  measurable_head_seen measurable_rest_seen bank_of_estimate)
open Equator.Contact.Outer.Entry.Reveal (seen seen_le)
open Recovery.Relay.Label (decode mark)
open Surface.Plane.Arm.Collar.Entry (Represented fixed_conditioning score)

variable {β : ℕ → Length.Band} {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {a : Config → K → Fin (N+1)} {b : Config → K}
    {A B P Q : Finset Sweep.Site} {η d : ℝ}

theorem ramp_of_estimate (b₀ : Length.Band)
    (ha : A ⊆ P) (hb : B ⊆ Q) (hPQ : Disjoint P Q) (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ n in atTop, Estimate (XY.freeState b₀) (seen P) (seen ↑(P \ A)) (seen ↑(Equator.Plane.layer n \ P)) b η)
    (hm : Measurable a)
    (hs : (∑ k, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState b₀).toMeasure (seen P) b k x -
      decode N (a x k)| ∂(XY.freeState b₀).toMeasure) ≤ η) :
    ramp (XY.freeState b₀) A B P Q a d := by
  intro f hf
  have hscore := eventually_score (f := fun m => f m ∘ head A P m) b hm hf he hs
  filter_upwards [h,Equator.Plane.Limit.eventually_layer Q] with n hn hq
  filter_upwards [hscore,fixed_conditioning (A := A) b₀ hb hPQ hq he] with m hm hf
  exact (hn.digit (measurable_head A P m) (measurable_rest B P Q n m)
    (measurable_head_seen ha m) (measurable_rest_seen m hq hPQ hb)
    (f m) (tag (f m)) hm (hf (f m))).trans hd

variable {Ξ E : Type*} {J : MeasurableSpace E} [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {μ : @Measure E e} [IsFiniteMeasure μ]
    {π : ℕ → Ξ → Config} {G : Ξ → E} {U V P₀ Q₀ : ℕ → Finset Sweep.Site}
    [MeasurableSpace K] [MeasurableSingletonClass K]
    {u : E → K} {v : ℕ → Config → K}

/-- A transported finite signal on the whole face gives a finite
strong face label and an eventual bound on its digit redraw. -/
theorem face_control
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (ht : ProjectionTransport ρ β μ π G (fun i => seen (P₀ i)) J)
    (hrep : Represented ρ β μ π G J)
    (hu : Measurable u) (hv : ∀ i, Measurable (v i))
    (hmark : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    (hg : ∀ᶠ i in atTop, U i ⊆ P₀ i ∧ V i ⊆ Q₀ i ∧ Disjoint (P₀ i) (Q₀ i))
    (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ i in atTop, ∀ᶠ n : ℕ in atTop,
      Estimate (XY.freeState (β i)) (seen (P₀ i)) (seen ↑(P₀ i \ U i)) (seen ↑(Equator.Plane.layer n \ P₀ i)) (v i) η) :
    FaceBound ρ β π G U V P₀ Q₀ d := by
  obtain ⟨N,a,f,ha,hf,hS,herr⟩ := score hπ hG ht hrep hu hv hmark he
  refine ⟨K → Fin (N+1),inferInstance,inferInstance,a,f,ha,hf,hS,?_⟩
  filter_upwards [hg,h,herr] with i hi h₁ h₂
  exact ramp_of_estimate (β i) hi.1 hi.2.1 hi.2.2 he hd h₁
    (measurable_to_countable' fun j => seen_le _ _ (hf i j)) h₂

/-- A transported finite signal on the ring gives an eventual bound
on the ring redraw with a fixed finite label space. -/
theorem ring_control (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (ht : ProjectionTransport ρ β μ π G (fun i => seen ↑(P₀ i \ U i)) J)
    (hrep : Represented ρ β μ π G J)
    (hu : Measurable u) (hv : ∀ i, Measurable (v i))
    (hmark : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    (he : 0 < η) (hd : 12*η ≤ d)
    (h : ∀ᶠ i in atTop,
      Estimate (XY.freeState (β i)) (seen ↑(P₀ i \ U i)) ⊥ (seen ↑(Q₀ i \ V i)) (v i) η) :
    RingBound β U V P₀ Q₀ d := by
  obtain ⟨N,_,f,_,hf,_,herr⟩ := score hπ hG ht hrep hu hv hmark he
  refine ⟨K → Fin (N+1),inferInstance,inferInstance,f,hf,?_⟩
  filter_upwards [h,herr] with i h₁ h₂
  exact bank_of_estimate he hd h₁ (measurable_to_countable' fun j => seen_le _ _ (hf i j)) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Enlarge.Entry
end
