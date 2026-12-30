module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Cancellation

/-! One quantization of the limiting forecasts and corresponding
finite labels in each thermal record. The labels converge jointly
and approximate the original predictions in mean absolute error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open Opening (ProjectionTransport)
open Equator.Plane.Bridge (Config)
open StatisticalMechanics.PhaseDiagram
open Recovery.Relay.Label (code decode measurable_code strong_forecast_label)
open Equator.Contact.Outer
open Equator.Contact.Outer.Redraw (flag)

variable {Ξ E : Type*} {J : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} {μ : @Measure E e} {β : ℕ → Length.Band}
    {π : ℕ → Ξ → Config} {G : Ξ → E} {D : ℕ → MeasurableSpace Config}
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ]
    {B : Type} [Fintype B] [DecidableEq B]
    {F : B → E → ℝ} {P : B → ℕ → Config → ℝ}

/-- The recovered finite label tracks the limiting label indicators and
approximates the original forecasts in mean absolute error. -/
theorem forecast (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ β μ π G D J) (hrep : Represented ρ β μ π G J)
    (hF : ∀ k, Measurable[J] (F k))
    (hUnit : ∀ k, ∀ᵐ ξ ∂μ, 0 ≤ F k ξ ∧ F k ξ ≤ 1)
    (hP : ∀ k, Square ρ (fun n => P k n ∘ π n) (F k ∘ G))
    (hPm : ∀ k n, Measurable (P k n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, let L (x : E) (k : B) := code N (F k x)
      ∃ A : ℕ → Config → B → Fin (N+1),
        (∀ i, MeasurableSet[e] (L ⁻¹' {i})) ∧
        (∀ n i, MeasurableSet[D n] (A n ⁻¹' {i})) ∧
        (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L (G x)))) ∧
        ∀ᶠ n in atTop, (∑ k, ∫ ω, |P k n ω - decode N (A n ω k)| ∂(XY.freeState (β n)).toMeasure) ≤ ε := by
  obtain ⟨N,_,hbound⟩ := strong_forecast_label (ρ := ρ) le_rfl
    (fun k => ((hF k).mono hd.limit le_rfl).comp hG.measurable)
    (fun k => hG.quasiMeasurePreserving.ae (hUnit k)) hP hε
  let L (x : E) (k : B) := code N (F k x)
  have hLm : Measurable[J] L :=
    @Measurable.of_eval E B (fun _ => Fin (N+1)) J _ _ fun k => (measurable_code N).comp (hF k)
  let q := Fintype.equivFin (B → Fin (N+1))
  let a : Redraw.Label J := ⟨_,q ∘ L,fun i => ((measurable_of_countable q).comp hLm)
    (measurableSet_singleton i)⟩
  obtain ⟨C,hC,hCs⟩ := projected_label hπ hd hrep a (q fun _ => 0)
  let A (n : ℕ) (ω : Config) := q.symm (C n ω)
  have hA (n : ℕ) (i : B → Fin (N+1)) : MeasurableSet[D n] (A n ⁻¹' {i}) := by
    have he : A n ⁻¹' {i} = C n ⁻¹' {q i} := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_singleton_iff,A,Equiv.symm_apply_eq]
    rw [he]
    exact hC n (q i)
  have hflag (i : B → Fin (N+1)) (r : Fin (Fintype.card (B → Fin (N+1)))) :
      flag i (q.symm r) = flag (q i) r := by
    simp only [flag,Equiv.symm_apply_eq]
  have hs (i : B → Fin (N+1)) :
      Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L (G x))) := by
    simpa only [a,Function.comp_apply,A,← hflag,Equiv.symm_apply_apply] using hCs (q i)
  refine ⟨N,A,fun i => (hLm.mono hd.limit le_rfl) (measurableSet_singleton i),hA,hs,?_⟩
  filter_upwards [hbound (fun n x => A n (π n x)) hs] with n hn
  have hAm : Measurable (A n) := measurable_to_countable' fun i => hd.le n _ (hA n i)
  have he (k : B) : (∫ x, |P k n (π n x) - decode N (A n (π n x) k)| ∂ρ) =
      ∫ ω, |P k n ω - decode N (A n ω k)| ∂(XY.freeState (β n)).toMeasure := by
    let f (ω : Config) := |P k n ω - decode N (A n ω k)|
    have hf : Measurable f := continuous_abs.measurable.comp ((hPm k n).sub
      ((measurable_of_countable (decode N)).comp ((measurable_pi_apply k).comp hAm)))
    change (∫ x, f (π n x) ∂ρ) = ∫ ω, f ω ∂(XY.freeState (β n)).toMeasure
    rw [← integral_map (hπ n).measurable.aemeasurable hf.aestronglyMeasurable, (hπ n).map_eq]
  simpa only [Function.comp_apply,he] using hn

open Recovery.Relay.Label (mark mark_measurable mark_unit condExp_unit)

private theorem mem_mark {Ω I : Type*} [MeasurableSpace Ω] [MeasurableSpace I]
    [MeasurableSingletonClass I] {ν : Measure Ω} [IsFiniteMeasure ν] {u : Ω → I}
    (hu : Measurable u) (i : I) : MemLp (mark u i) 2 ν :=
  MemLp.of_bound (mark_measurable hu i).aestronglyMeasurable 1
    (.of_forall fun x => (Real.norm_of_nonneg (mark_unit u i x).1).trans_le (mark_unit u i x).2)

variable [MeasurableSpace B] [MeasurableSingletonClass B]

theorem score (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ β μ π G D J) (hrep : Represented ρ β μ π G J)
    {u : E → B} {v : ℕ → Config → B} (hu : Measurable u) (hv : ∀ n, Measurable (v n))
    (h : ∀ k, Square ρ (fun n => mark (v n) k ∘ π n) (mark u k ∘ G))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : E → B → Fin (N+1)) (f : ℕ → Config → B → Fin (N+1)),
      (∀ i, MeasurableSet[e] (a ⁻¹' {i})) ∧
      (∀ n i, MeasurableSet[D n] (f n ⁻¹' {i})) ∧
      (∀ i, Square ρ (fun n x => flag i (f n (π n x))) (fun x => flag i (a (G x)))) ∧
      ∀ᶠ n in atTop, (∑ k, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState (β n)).toMeasure (D n) (v n) k x -
        decode N (f n x k)| ∂(XY.freeState (β n)).toMeasure) ≤ ε := by
  let F (k : B) := Recovery.Relay.Label.forecast μ J u k
  let P (k : B) (n : ℕ) := Recovery.Relay.Label.forecast (XY.freeState (β n)).toMeasure (D n) (v n) k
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Entry
