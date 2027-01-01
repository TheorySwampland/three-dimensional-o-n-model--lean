module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupation

/-! Pass the product outside a deleted word through the actual
cap integral. Only the mass factors of the deleted entries leave
the law, with all remaining initial sensors kept together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


set_option maxHeartbeats 1000000 in
theorem weights {C : ℝ} (hC : 0 < C) (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (hg : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
      (fun i => Translation.Placement.sample hν S m L (j₀ i)))
    (ha : ∀ z ∈ (((T n).zone ∪ box (s n))), Follow ρ.toMeasure (fun i => ((Pixels.samples p σ₀ h ht s D)) (n,i))
      r₀.kernel B π (shrink Δ m ∘ G) z)
    (hy : ∀ᶠ i in atTop, ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i) = Chain.radius m L (j₀ i))
    (hv : ∀ i ∈ box r, v+i ∈ (((T n).zone ∪ box (s n))))
    (hu : Recovery.Block.Generates U (normalizedLaw Q) u)
    (R : ℕ) (q : Row j) :
    Tendsto (fun i => ∫ ω in atom u j (Planar.Recovery.Strong.Mesh.field S (zoom (axialUnit hν) Δ R)
        (Meet.Restart.mesh (combine R (Chain.radius m L (j₀ i))))) q,
      outer ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)) (n,i) C v r ω ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, flag u q (center Δ m R v ω) * weighted B (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C
        (shrink Δ m ω) ∂(normalizedLaw Q).toMeasure)) := by
  refine (exterior hΔ hg ha (half h ht) (position hv) C hu R v q).congr' ?_
  filter_upwards [hy] with i hi
  let a := ((Pixels.samples p σ₀ h ht s D)) (n,i)
  have he : ∀ j ∈ box r, v+j ∈ a.layout.leaf := hv
  have hm : Measurable (weighted (a.readout r₀.kernel) (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C) := by
    have hh : Extract.outer (a.raw r₀.kernel (K (n,i))) a.prices (Extract.place he) C =
        weighted (a.readout r₀.kernel) (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C :=
      funext fun _ => exact_outer a (K (n,i)) _ _ _
    rw [← hh]
    exact (Extract.outer_bounded _ _ _ hC).1
  simp_rw [occupied p σ₀ h ht K y hv,hi]
  exact (cap_integral hν hS hm m (Chain.radius m L (j₀ i)) R v u q Δ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! Pass to reflected observations by one measure-preserving
change of variables. The normalization may be any positive
bound for the actual exterior at this fixed depth. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap

open Finset MeasureTheory StatisticalMechanics Filter Critical
open Planar.Recovery
open Planar.Recovery.Cell (Row atom)
open scoped Classical Topology ENNReal
local notation "Ω" => SpinConfiguration 2

open NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter.Restart (wide)
open Joining.Experiment.Reading (shrink reciprocalWidth)
open Selection.Letter.Packet.Field.Annulus (move_preserving measurable_move)
variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ : ℝ}
    {z : Spacing → Spacing} {m R L : ℕ} {v : Site}

open Planar.Recovery (Cut)
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)
open QFTInfra.Foundation (Point)
variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {F : ℕ → Ω → Field 2} {G : X → Field 2} {π : ℕ → X → Ω}
    {U : Set (Point 2)} {u : ℕ → Cut} {j : ℕ} {q : Row j}

open UniqueCFT.Report (Law)
open Joining.Experiment (Sample)
open Joining.Experiment.Reading (Follow weighted exterior_test exact_outer)
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] [Nonempty A]
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {B : Reference.Sensor (Field 2) (Word A m)}
    {hν : IsFreeBoundaryState betaChi ν} {j₀ : ℕ → ℕ}
    {Z : Finset Site} {r : ℕ}
    {w : ↥Z → Word A m → ℝ}

open Joining.Experiment (Pixels Profile)
open Translation (Tilt)
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {τ δ H₀ κ η : ℝ} {n : ℕ} {T : ℕ → Tilt (Word A m)}
    {s : ℕ → ℕ} {D : ℕ × ℕ → ℕ}
    {r₀ : Carrier.Tier.Route A (Word A m)}
    (p : ℕ × ℕ → Pixels A) (σ₀ : Ω) (h : ∀ n, (T n).Disk δ H₀) (ht : |τ| < δ)
    (K : ℕ × ℕ → ℕ → Site → Word A m → Law A)
    (y : ∀ i, Profile ν r₀ κ η (D i))


open Recovery.Layer.Match
variable {payoff : (Probe → ℝ) → ℝ} {C : ℝ}

theorem recenter (hΔ : Stress.ConformalLaw Q Δ) (h : Measurable payoff)
    {Y : Field 2 → ℝ}
    (he : ∀ ω, Y ω = cutoff payoff C (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω)))
    (u : ℕ → Cut) (q : Row j) :
    (∫ ω, flag u q (center Δ m R v ω) * Y ω ∂(normalizedLaw Q).toMeasure) =
      ∫ ω in {ω | Planar.Recovery.Cell.read u j ω = q}, cutoff payoff C (Reference.Reflection.read (reflectedAt Δ) ω)
        ∂(normalizedLaw Q).toMeasure := by
  let A := {ω | Planar.Recovery.Cell.read u j ω = q}
  have ha : MeasurableSet A := Planar.Recovery.Cell.measurable_read u j (measurableSet_singleton q)
  have hm := ((h.div_const C).comp (Reference.Reflection.measurable_read (reflectedAt Δ))).indicator ha
  have hc := center_preserving hΔ m R v
  have ht := integral_map (μ := (normalizedLaw Q).toMeasure)
    hc.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hc.map_eq,integral_indicator ha] at ht
  refine Eq.trans ?_ ht.symm
  refine integral_congr_ae (.of_forall fun ω => ?_)
  dsimp only
  rw [he,flag]
  simp only [Set.indicator,A,Set.mem_ofPred_eq,ite_mul,one_mul,zero_mul]
  by_cases hh : Planar.Recovery.Cell.read u j (center Δ m R v ω) = q <;> simp [hh,cutoff]

set_option maxHeartbeats 1000000 in
theorem entry (hC : 0 < C) (hS : IsRawField S) (hΔ : Stress.ConformalLaw Q Δ)
    (hg : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
      (fun i => Translation.Placement.sample hν S m L (j₀ i)))
    (ha : ∀ z ∈ (((T n).zone ∪ box (s n))), Follow ρ.toMeasure (fun i => ((Pixels.samples p σ₀ h ht s D)) (n,i))
      r₀.kernel B π (shrink Δ m ∘ G) z)
    (hy : ∀ᶠ i in atTop, ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i) = Chain.radius m L (j₀ i))
    (hv : ∀ i ∈ box r, v+i ∈ (((T n).zone ∪ box (s n))))
    (hu : Recovery.Block.Generates U (normalizedLaw Q) u)
    (hm : Measurable payoff)
    (he : ∀ ω, weighted B (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) 1 (shrink Δ m ω) =
      payoff (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω))) (q : Row j) :
    Tendsto (fun i => ∫ ω in atom u j (Planar.Recovery.Strong.Mesh.field S (zoom (axialUnit hν) Δ R)
        (Meet.Restart.mesh (combine R (Chain.radius m L (j₀ i))))) q,
      outer ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)) (n,i) C v r ω ∂ν.toMeasure) atTop
      (𝓝 (∫ ω in {ω | Planar.Recovery.Cell.read u j ω = q}, cutoff payoff C (Reference.Reflection.read (reflectedAt Δ) ω)
        ∂(normalizedLaw Q).toMeasure)) := by
  have hx (ω) : weighted B (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C (shrink Δ m ω) =
      cutoff payoff C (Reference.Reflection.read (reflectedAt Δ) (center Δ m R v ω)) := by
    rw [cutoff,← he,weighted,weighted,div_one]
  rw [← recenter hΔ hm (Y := fun ω => weighted B (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C (shrink Δ m ω)) hx]
  exact weights p σ₀ h ht K y hC hS hΔ hg ha hy hv hu R q

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
