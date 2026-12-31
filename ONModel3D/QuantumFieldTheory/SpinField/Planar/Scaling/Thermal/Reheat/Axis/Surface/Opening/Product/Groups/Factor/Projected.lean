module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Groups.Factor.Approx

/-! If the upper magnetic record is covered by the two side records, any strongly
transported finite unit family on the upper lattice record factors approximately
through actual finite labels on the sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product

open StatisticalMechanics.PhaseDiagram Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Plane.Bridge (Config)
open Filter MeasureTheory Recovery.Separation.Transfer
open Recovery.Relay.Label (clip)
open Equator.Contact.Outer.Redraw (Label flag)
open scoped Topology

/-- The joined magnetic record may capture the strong limit through projection,
without a measurability assumption on a particular representative of the limit. -/
theorem factor_projected {Ξ E K : Type*} {J JU JV : MeasurableSpace E} [Fintype K] [Nonempty E]
    [MeasurableSpace Ξ] [e : MeasurableSpace E]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {μ : Measure E} [IsProbabilityMeasure μ]
    {β : ℕ → Length.Band} {π : ℕ → Ξ → Config} {G : Ξ → E}
    (hπ : ∀ n, MeasurePreserving (π n) ρ (XY.freeState (β n)).toMeasure) (hG : MeasurePreserving G ρ μ)
    {D DU DV : ℕ → MeasurableSpace Config}
    (hD : ProjectionTransport ρ β μ π G D J)
    (hU : ProjectionTransport ρ β μ π G DU JU) (hV : ProjectionTransport ρ β μ π G DV JV)
    (hrepU : Surface.Plane.Arm.Collar.Entry.Represented ρ β μ π G JU) (hrepV : Surface.Plane.Arm.Collar.Entry.Represented ρ β μ π G JV)
    (hcover : J ≤ JU ⊔ JV) {u : K → E → ℝ} {P : K → ℕ → Config → ℝ}
    (hu : ∀ k, MemLp (u k) 2 μ) (hPm : ∀ k n, Measurable[D n] (P k n))
    (hP : ∀ k, Square ρ (fun n => P k n ∘ π n) (u k ∘ G))
    (hPb : ∀ k n σ, 0 ≤ P k n σ ∧ P k n σ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : Label JU) (R : Label JV) (c : K → Fin L.size × Fin R.size → ℝ)
      (A : ℕ → Config → Fin L.size) (B : ℕ → Config → Fin R.size),
      (∀ n i, MeasurableSet[DU n] (A n ⁻¹' {i})) ∧
      (∀ n i, MeasurableSet[DV n] (B n ⁻¹' {i})) ∧
      (∀ i, Square ρ (fun n x => flag i (A n (π n x))) (fun x => flag i (L.read (G x)))) ∧
      (∀ i, Square ρ (fun n x => flag i (B n (π n x))) (fun x => flag i (R.read (G x)))) ∧
      (∀ k y, 0 ≤ c k y ∧ c k y ≤ 1) ∧
      ∀ᶠ n in atTop, ∀ k, (∫ x, (P k n (π n x) - c k (A n (π n x),B n (π n x)))^2 ∂ρ) ≤ ε := by
  let _ : MeasurableSpace E := e
  let v (k : K) := μ[u k | J]
  let w (k : K) := clip ∘ v k
  have hVm (k : K) : Measurable[J] (v k) := stronglyMeasurable_condExp.measurable
  have hWm (k : K) : Measurable[JU ⊔ JV] (w k) :=
    (Recovery.Relay.Label.measurable_clip.comp (hVm k)).mono hcover le_rfl
  have hproj (k : K) : Square ρ (fun n => P k n ∘ π n) (v k ∘ G) := by
    have hPi (n : ℕ) : MemLp (P k n) 2 (XY.freeState (β n)).toMeasure :=
      mem_unit ((hPm k n).mono (hD.le n) le_rfl) (hPb k n)
    have he (n : ℕ) : (XY.freeState (β n)).toMeasure[P k n | D n] = P k n :=
      condExp_of_stronglyMeasurable (hD.le n) (hPm k n).stronglyMeasurable ((hPi n).integrable one_le_two)
    simpa only [he] using hD.project (hu k) hPi (hP k)
  have hW (k : K) : Square ρ (fun n => P k n ∘ π n) (w k ∘ G) :=
    square_clip_limit (hproj k) (((hVm k).mono hD.limit le_rfl).comp hG.measurable)
      (fun n x => hPb k n (π n x))
  obtain ⟨L,R,c,A,B,hA,hB,hSA,hSB,hc,_,herr⟩ :=
    factor_unit hπ hG hU hV hrepU hrepV hWm
      (fun k x => ⟨Recovery.Relay.Label.clip_nonneg (v k x),Recovery.Relay.Label.clip_le_one (v k x)⟩)
      hW hPb hε
  exact ⟨L,R,c,A,B,hA,hB,hSA,hSB,hc,herr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product
end
