module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ProductTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Block.Leaf

/-! Remove the designated inner factors on the common exterior label set and pass an additional test through all of the remaining prices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open Critical NonGaussian
open Carrier.Spin.Joint (Accompanies)
open Equator.Rigid (normalizedLaw)
open Translation (Tilt)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {S : LatticeFamily} {Q : FieldLaw 2} {p : RealTest} {L m : ℕ}
    {W : Reader A} {c : Spacing} {P : ∀ i, Recovery.Letter.Sensor A 0 (Chain.radius m L i)}
    {u : ℕ × ℕ → Sample A m} {T : ℕ → Tilt (Word A m)}
    {R₀ : ℕ → Reference.Sensor (Field 2) (Word A m)} {s : ℕ → ℕ}
    {r : Tier.Route A (Word A m)} {κ η Δ : ℝ} {w : ℕ → Letters A}
    {y : ∀ j, Profile ν r κ η (u j).depth} {o v k t : ℕ → ℕ → ℕ}


open Recovery.Layer.Band.Tree (combine extent)
open Recovery.Plane (Realization)
open Translation.Placement (sample)

open Seed.Extract (outside)
open Recovery.Separation.Transfer (Vanishes)

local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {X : Type} [MeasurableSpace X] {ρ : ProbabilityMeasure X}
    {G : X → Field 2} {π : ℕ → X → SpinConfiguration 2}
    {j : ℕ → ℕ} {n R : ℕ} {Z : Finset Site} {τ δ B : ℝ}
    {H : Word A m → Law A} {a : ℕ → Sample A m}
    {S₀ : Reference.Sensor (Field 2) (Word A m)}
    {U : ℕ → SpinConfiguration 2 → ℝ} {V : Field 2 → ℝ}

def weighted {Y : Type} [MeasurableSpace Y] (P : Reference.Sensor Y (Word A m))
    (w : ↥Z → Word A m → ℝ) (e : ↥(box R) ↪ ↥Z) (c : ℝ) (y : Y) :=
  (∏ z ∈ outside e, (P.read y z.val).mean (w z))/c

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem exterior_test (hΔ : Stress.ConformalLaw Q Δ)
    (hg : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
      (fun i => Translation.Placement.sample hν S m L (j i)))
    (ha : ∀ z ∈ Z, Follow ρ.toMeasure a H S₀ π (shrink Δ m ∘ G) z)
    (hu : ∀ i, Check (U i) 1) (hv : Check V 1)
    (he : Vanishes ρ.toMeasure (fun i x => U i (π i x) - V (G x)))
    {w : ↥Z → Word A m → ℝ} (hw : ∀ z b, w z b ∈ Set.Icc (0:ℝ) 2)
    (e : ↥(box R) ↪ ↥Z) (C : ℝ) :
    Tendsto (fun i => ∫ σ, U i σ * weighted ((a i).readout H) w e C σ ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, V ω * weighted S₀ w e C (shrink Δ m ω) ∂(normalizedLaw Q).toMeasure)) := by
  have h := weighted_product (I := ↥(outside e))
    (f := fun z i σ => ((a i).readout H).read σ z.val.val)
    (g := fun z ω => S₀.read (shrink Δ m ω) z.val.val)
    (w := fun z => w z.val) (ρ := ρ) (μ := ν) (ν := normalizedLaw Q) hg.mesh hg.field hu hv he
    (fun z i b => ((a i).readout H).measurable z.val.val b)
    (fun z b => (S₀.measurable z.val.val b).comp (preserving hΔ m).measurable)
    (fun z => hw z.val) (fun z => ha z.val.val z.val.property) C
  unfold weighted
  simp_rw [← prod_attach (outside e)]
  exact h

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
set_option maxHeartbeats 900000 in
theorem exact_outer (q : Sample A m) (K : ℕ → Site → Word A m → Law A)
    (e : ↥(box R) ↪ ↥q.layout.leaf) (C : ℝ) (σ : SpinConfiguration 2) :
    Seed.Extract.outer (q.raw H K) q.prices e C σ =
      weighted (q.readout H) q.prices.factor e C σ := by
  unfold Seed.Extract.outer weighted
  refine congrArg (· / C) (prod_congr rfl fun z _ => ?_)
  change _ = ((q.base H).start H (StatisticalMechanics.LayerBridge.Exterior.read q.layout.region σ) z.val).mean _
  rw [Rows.start,dite_eq_left z.property]
  rfl

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
