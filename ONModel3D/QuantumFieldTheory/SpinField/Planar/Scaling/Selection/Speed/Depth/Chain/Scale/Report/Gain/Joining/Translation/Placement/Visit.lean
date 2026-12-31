module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Test

/-! At fixed depth only finitely many discrepancies need be tested, so a single lattice visit serves them all. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Carrier.Spin.Joint (FiniteReader)
open Selection.Letter.Packet.Field (origin probability)
open Recovery.Separation.Transfer (Square Vanishes)
open Recovery.Plane (Realization)
variable {Ξ Ω : Type} [MeasurableSpace Ξ] [MeasurableSpace Ω]
    {ρ : Measure Ξ} {ν : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {S : Set (Point 2)} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {F : ℕ → Ω → Field 2} {D : Field 2 → Field 2}

variable {q : Sequence μ U} {d : Cell μ U S}
    {L : ℕ → Ω → Law A} {k : ℕ → ℕ} {ε : ℕ → ℝ}

variable {ι : Type} {l : Filter ι} {β : ProbabilityMeasure Ω} {Y : ι → Ω → Field 2}

theorem checked_eventually (h : Continuous D) (hd : MeasurePreserving D μ.toMeasure μ.toMeasure)
    (hy : ∀ i, Measurable (Y i)) (ht : Tendsto (fun i => β.map (Y i)) l (𝓝 μ))
    (q : Sequence μ U) (d : Cell μ U S) (k : ℕ) {δ : ℝ} (he : 0 < δ) :
    ∀ᶠ i in l, Checked β.toMeasure (Y i) D q d k δ := by
  have h₁ (j : Fin (k+1)) (x : A) :
      ∀ᶠ i in l, (∫ σ, |(q.read d k (D (Y i σ))).mass x -
        (q.read d j.val (D (Y i σ))).mass x| ∂β.toMeasure) ≤ q.pair d x k j.val + δ := by
    let f := q.shifted d h x k j.val
    have hh := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht f
    have hm : (∫ ω, f ω ∂μ.toMeasure) = q.pair d x k j.val :=
      q.shifted_integral d h hd x k j.val
    rw [hm] at hh
    filter_upwards [hh.eventually_le_const (lt_add_of_pos_right _ he)] with i hi
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (hy i).aemeasurable f.continuous.measurable.aestronglyMeasurable] at hi
    exact hi
  filter_upwards [eventually_all.mpr fun j => eventually_all.mpr (h₁ j)] with i hi j hj x
  exact hi ⟨j,Nat.lt_succ_of_le hj⟩ x

theorem checked_many {J : Type} [Fintype J]
    (h : Continuous D) (hd : MeasurePreserving D μ.toMeasure μ.toMeasure)
    (hy : ∀ i, Measurable (Y i)) (ht : Tendsto (fun i => β.map (Y i)) l (𝓝 μ))
    (q : Sequence μ U) (d : J → Cell μ U S) (k : ℕ) {δ : ℝ} (he : 0 < δ) :
    ∀ᶠ i in l, ∀ j, Checked β.toMeasure (Y i) D q (d j) k δ :=
  eventually_all.mpr fun j => checked_eventually h hd hy ht q (d j) k he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
