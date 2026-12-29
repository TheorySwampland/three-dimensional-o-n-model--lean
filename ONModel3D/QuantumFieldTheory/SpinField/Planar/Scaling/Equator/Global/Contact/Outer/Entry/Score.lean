module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! Approximate a joint report forecast by a local spin label, retaining
the strong limits of all its indicators on the original coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory
open Recovery.Separation.Transfer (Square)
open Recovery.Plane (ProjectionTransport)
open Recovery.Relay.Label (mark mark_measurable mark_unit condExp_unit decode)
open Redraw (flag)

private theorem mem_mark {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] {ν : Measure Ω} [IsFiniteMeasure ν] {u : Ω → I}
    (hu : Measurable u) (i : I) : MemLp (mark u i) 2 ν :=
  MemLp.of_bound (mark_measurable hu i).aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (mark_unit u i x).1).trans_le (mark_unit u i x).2)

variable {Ξ E Ω : Type*} {J : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {μ : @Measure E e} {ν : @Measure Ω m}
    {π : ℕ → Ξ → Ω} {G : Ξ → E} {D : ℕ → MeasurableSpace Ω}
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Type} [Fintype B] [DecidableEq B] [MeasurableSpace B] [MeasurableSingletonClass B]

theorem score (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ ν μ π G D J) (hrep : Represented ρ ν μ π G J)
    {u : E → B} {v : ℕ → Ω → B} (hu : Measurable u) (hv : ∀ n, Measurable (v n))
    (h : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : E → B → Fin (N+1)) (f : ℕ → Ω → B → Fin (N+1)),
      (∀ i, MeasurableSet[e] (a ⁻¹' {i})) ∧
      (∀ n i, MeasurableSet[D n] (f n ⁻¹' {i})) ∧
      (∀ i, Square ρ (fun n x => flag i (f n (π n x))) (fun x => flag i (a (G x)))) ∧
      ∀ᶠ n in atTop, (∑ k, ∫ x, |Recovery.Relay.Label.forecast ν (D n) (v n) k x -
        decode N (f n x k)| ∂ν) ≤ ε := by
  let F (k : B) := Recovery.Relay.Label.forecast μ J u k
  let P (k : B) (n : ℕ) := Recovery.Relay.Label.forecast ν (D n) (v n) k
  have hF (k : B) : Measurable[J] (F k) := stronglyMeasurable_condExp.measurable
  have hU (k : B) : ∀ᵐ y ∂μ, 0 ≤ F k y ∧ F k y ≤ 1 :=
    condExp_unit hd.limit (mark_measurable hu k) (mark_unit u k)
  have hP (k : B) : Square ρ (fun n => P k n ∘ π n) (F k ∘ G) :=
    hd.project (X := mark u k) (Z := fun n => mark (v n) k)
      (mem_mark hu k) (fun n => mem_mark (hv n) k) (h k)
  have hm (k : B) (n : ℕ) : Measurable (P k n) :=
    (show Measurable[D n] (P k n) from stronglyMeasurable_condExp.measurable).mono (hd.le n) le_rfl
  obtain ⟨N,f,ha,hf,hs,he⟩ := forecast hπ hG hd hrep hF hU hP hm hε
  exact ⟨N,_,f,ha,hf,hs,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
