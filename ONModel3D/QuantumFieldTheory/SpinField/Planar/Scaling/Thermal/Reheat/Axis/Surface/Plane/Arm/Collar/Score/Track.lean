module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Score.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Score.Track
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport

/-! Track digit labels and projected indicators on the moving
thermal rows. Both the row and its resolution may vary. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Filter Finset MeasureTheory StatisticalMechanics
open Scaling.Equator.Contact.Outer
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Separation.Transfer (Square)
open Recovery.Relay.Label (decode clip clip_nonneg clip_le_one measurable_clip)
open Redraw (flag)
open Equator.Contact.Outer.Entry.Reveal (seen)
open StatisticalMechanics.PhaseDiagram
open scoped Topology

export Recovery.Plane.Arm.Collar (seen_face combine_limits)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Length.Band} {μ : FieldLaw 2}

theorem plane_limit {F : ℕ → Config → ℝ} {g : Field 2 → ℝ}
    (hG : MeasurePreserving G ρ μ.toMeasure)
    (hP : Opening.Transports ρ β μ π G (fun _ => Recovery.Plane.face) zeroRecord)
    (hfm : ∀ i, Measurable[Recovery.Plane.face] (F i))
    (hf : ∀ i σ, 0 ≤ F i σ ∧ F i σ ≤ 1)
    (hg : Measurable g) (hg' : ∀ φ, 0 ≤ g φ ∧ g φ ≤ 1)
    (hs : Square ρ (fun i => F i ∘ π i) (g ∘ G)) :
    ∃ g₀ : Field 2 → ℝ, Measurable[zeroRecord] g₀ ∧ (∀ φ, |g₀ φ| ≤ 1) ∧
      Square ρ (fun i => F i ∘ π i) (g₀ ∘ G) := by
  have hF (i : ℕ) := Multiply.mem_unit (ν := (XY.freeState (β i)).toMeasure) ((hfm i).mono Recovery.Plane.face_le le_rfl) (hf i)
  have hS := hP.project (Multiply.mem_unit (ν := μ.toMeasure) hg hg') hF hs
  have hEq (i : ℕ) : (XY.freeState (β i)).toMeasure[F i | Recovery.Plane.face] = F i :=
    condExp_of_stronglyMeasurable Recovery.Plane.face_le (hfm i).stronglyMeasurable
      ((hF i).integrable one_le_two)
  simp_rw [hEq] at hS
  let g₁ := μ.toMeasure[g | zeroRecord]
  let g₀ := clip ∘ g₁
  have h₁ : Measurable[zeroRecord] g₁ := stronglyMeasurable_condExp.measurable
  have h₀ : Measurable[zeroRecord] g₀ := measurable_clip.comp h₁
  have hb : ∀ φ, |g₀ φ| ≤ 1 := fun φ => (abs_of_nonneg (clip_nonneg (g₁ φ))).trans_le (clip_le_one _)
  have ht := Multiply.square_clip_limit hS ((h₁.mono hP.limit le_rfl).comp hG.measurable)
    (fun i ξ => hf i (π i ξ))
  exact ⟨g₀,h₀,hb,ht⟩

variable {A B : ℕ → Finset UniqueCFT.Entropy.Sweep.Site} {K : Type} [Fintype K] [DecidableEq K]
    {N : ℕ} {u : ℕ → Config → K → Fin (N+1)} {b : ℕ → Config → K} {η : ℝ}

omit [IsProbabilityMeasure ρ] in
theorem choose_digits (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure)
    (hAB : ∀ i, A i ⊆ B i)
    (hm : ∀ i j, MeasurableSet[seen (B i)] (u i ⁻¹' {j})) (hη : 0 < η)
    (hs : ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState (β i)).toMeasure
      (seen (B i)) (b i) j x - decode N (u i x j)| ∂(XY.freeState (β i)).toMeasure) ≤ η) :
    ∃ (k : ℕ → ℕ) (f : ∀ i, Equator.Contact.Outer.Entry.Head (A i) (B i) (k i) → K → Fin (N+1)),
      (∀ j, Tendsto (fun i => ∫ ξ,
        ((indicator (hAB i) (f i) j).value (π i ξ) - flag j (u i (π i ξ)))^2 ∂ρ)
        atTop (𝓝 0)) ∧
      ∀ᶠ i in atTop, (∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState (β i)).toMeasure
        (seen (B i)) (b i) j x - decode N (f i (Equator.Contact.Outer.Entry.head (A i) (B i) (k i) x) j)|
        ∂(XY.freeState (β i)).toMeasure) ≤ η + η := by
  let I := K → Fin (N+1)
  choose f hf using fun i => Equator.Contact.Outer.Entry.approx_split (ν := (XY.freeState (β i)).toMeasure) (hAB i) (hm i)
  have hF (i : ℕ) : Equator.Contact.Outer.Entry.Face (XY.freeState (β i)).toMeasure (A i) (B i) (u i) (f i) := hf i
  have hM (i : ℕ) : Measurable (u i) :=
    measurable_to_countable' fun j => Equator.Contact.Outer.Entry.Reveal.seen_le _ _ (hm i j)
  let error (i m : ℕ) (j : I) :=
    ∫ x, (flag j (f i m (Equator.Contact.Outer.Entry.head (A i) (B i) m x)) - flag j (u i x))^2 ∂(XY.freeState (β i)).toMeasure
  let budget (i : ℕ) (g : Config → I) :=
    ∑ j, ∫ x, |Recovery.Relay.Label.forecast (XY.freeState (β i)).toMeasure (seen (B i)) (b i) j x -
      decode N (g x j)| ∂(XY.freeState (β i)).toMeasure
  have hchoose (i : ℕ) : ∃ m : ℕ, (∀ j, error i m j ≤ 1/((i:ℝ)+1)) ∧
      (budget i (u i) ≤ η → budget i (f i m ∘ Equator.Contact.Outer.Entry.head (A i) (B i) m) ≤ η + η) := by
    have e₁ : ∀ᶠ m : ℕ in atTop, ∀ j : I, error i m j ≤ 1/((i:ℝ)+1) :=
      eventually_all.mpr fun j => ((hF i j).limit.eventually_lt_const (by positivity)).mono
        fun _ hm => hm.le
    have e₂ : ∀ᶠ m : ℕ in atTop,
        budget i (u i) ≤ η → budget i (f i m ∘ Equator.Contact.Outer.Entry.head (A i) (B i) m) ≤ η + η := by
      by_cases h : budget i (u i) ≤ η
      · exact (Equator.Contact.Outer.Entry.eventually_score (b i) (hM i) (hF i) hη h).mono fun _ hm _ => hm
      · exact .of_forall fun _ hi => (h hi).elim
    exact (e₁.and e₂).exists
  choose k hk using hchoose
  refine ⟨k,fun i => f i (k i),fun j => ?_,hs.mono fun i hi => (hk i).2 hi⟩
  have htrack : Tendsto (fun i => error i (k i) j) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun i => (hk i).1 j) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  refine htrack.congr fun i => ?_
  let g (x : Config) := (flag j (f i (k i) (Equator.Contact.Outer.Entry.head (A i) (B i) (k i) x)) - flag j (u i x))^2
  have hgm : Measurable g :=
    (((measurable_of_countable (flag j ∘ f i (k i))).comp (Equator.Contact.Outer.Entry.measurable_head _ _ _)).sub
      ((measurable_of_countable (flag j)).comp (hM i))).pow_const 2
  change (∫ x, g x ∂(XY.freeState (β i)).toMeasure) = _
  simp_rw [indicator_value]
  rw [← (hπ i).map_eq, integral_map (hπ i).measurable.aemeasurable hgm.aestronglyMeasurable]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
