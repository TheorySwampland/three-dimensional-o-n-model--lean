module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Relay.Label.Strong

/-! Read a fixed quantization of the limiting forecast in the
corresponding original-lattice observation. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry

open Filter MeasureTheory Recovery.Separation.Transfer
open Recovery.Plane (ProjectionTransport)
open Recovery.Relay.Label (code decode measurable_code strong_forecast_label)
open Redraw (flag)

variable {Ξ E Ω : Type*} {J : MeasurableSpace E}
    [MeasurableSpace Ξ] [e : MeasurableSpace E] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} {μ : @Measure E e} {ν : @Measure Ω m}
    {π : ℕ → Ξ → Ω} {G : Ξ → E} {D : ℕ → MeasurableSpace Ω}
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ]
    {B : Type} [Fintype B] [DecidableEq B]
    {F : B → E → ℝ} {P : B → ℕ → Ω → ℝ}

/-- The recovered finite label tracks the limiting label indicators and
approximates the original forecasts in mean absolute error. -/
theorem forecast (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hG : MeasurePreserving G ρ μ)
    (hd : ProjectionTransport ρ ν μ π G D J) (hrep : Represented ρ ν μ π G J)
    (hF : ∀ k, Measurable[J] (F k))
    (hUnit : ∀ k, ∀ᵐ ξ ∂μ, 0 ≤ F k ξ ∧ F k ξ ≤ 1)
    (hP : ∀ k, Square ρ (fun n => P k n ∘ π n) (F k ∘ G))
    (hPm : ∀ k n, Measurable (P k n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, let L (x : E) (k : B) := code N (F k x)
      ∃ A : ℕ → Ω → B → Fin (N+1),
        (∀ i, MeasurableSet[e] (L ⁻¹' {i})) ∧
        (∀ n i, MeasurableSet[D n] (A n ⁻¹' {i})) ∧
        (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L (G x)))) ∧
        ∀ᶠ n in atTop, (∑ k, ∫ ω, |P k n ω - decode N (A n ω k)| ∂ν) ≤ ε := by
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
  let A (n : ℕ) (ω : Ω) := q.symm (C n ω)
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
      ∫ ω, |P k n ω - decode N (A n ω k)| ∂ν := by
    let f (ω : Ω) := |P k n ω - decode N (A n ω k)|
    have hf : Measurable f := continuous_abs.measurable.comp ((hPm k n).sub
      ((measurable_of_countable (decode N)).comp ((measurable_pi_apply k).comp hAm)))
    change (∫ x, f (π n x) ∂ρ) = ∫ ω, f ω ∂ν
    rw [← integral_map (hπ n).measurable.aemeasurable hf.aestronglyMeasurable, (hπ n).map_eq]
  simpa only [Function.comp_apply,he] using hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Entry
end
