module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Discrete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Whole
import Mathlib.Tactic.Linarith

/-! Identify the finite normalization with the unweighted expectation
of the very same tilt, including all unoccupied padding ((T n).zone ∪ box (s n)). -/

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


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

set_option maxHeartbeats 650000 in
theorem mass (i : ℕ) :
    normalizer ((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)) t (n,i) =
      Reflect.Readout.expect ((((fun i => (((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)).volume t (n,i)).unweighted))) i) (Translation.weight (T n) τ) := by
  let a := ((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)).volume t (n,i)
  let F := Translation.weight (T n) τ
  have hf : Measurable F := Carrier.Spin.word_measurable (Translation.weight_support _ _)
  have hm : Measurable (fun x : Ω × a.State => a.input x.2) :=
    (measurable_of_finite a.input).comp measurable_snd
  change (∫ z, a.tilt.factor z ∂a.base.law) =
    ∫ w, F w ∂a.priorLaw.map (fun x => a.input x.2)
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable,← a.normalizer]
  refine integral_congr_ae (.of_forall fun x => ?_)
  exact Joining.Experiment.Prices.value_of_tilt
    (fun z _ y => (h n).half ht z y) ((p (n,i)).covers σ₀ (h n) ht)
    ((h n).positive ht) (a.input x.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! For every fixed outer index the original trial normalizer
converges to the pressure partition before the deletion. Positivity
then gives the required relative lower bound. -/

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


open Carrier Reference
open Reflect.Readout (expect)
variable {V : Type} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {J : Word A m → Law V} {b : V → A} {G₀ : Balance.Book (Word A m) V}
    (t : Balance.Track A r₀ J b G₀)

set_option maxHeartbeats 900000 in
theorem denominator
    (hm : ∀ x : ↥(((T n).zone ∪ box (s n))) → Word A m, Tendsto
      (fun i => (((Pixels.samples p σ₀ h ht s D)) (n,i)).moment ν r₀.kernel (((T n).zone ∪ box (s n))) x) atTop
        (𝓝 (entries (T n).base (((T n).zone ∪ box (s n))) x))) :
    ∀ᶠ i in atTop, ((T n).partition τ).re / 2 ≤ normalizer ((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)) t (n,i) := by
  have he (x : ↥(((T n).zone ∪ box (s n))) → Word A m) : Tendsto
      (fun i => entries ((((fun i => (((Sample.family r₀.kernel ((Pixels.samples p σ₀ h ht s D)) hν K)).volume t (n,i)).unweighted))) i) (((T n).zone ∪ box (s n))) x) atTop (𝓝 (entries (T n).base (((T n).zone ∪ box (s n))) x)) := by
    refine (hm x).congr' (.of_forall fun i => ?_)
    let a := ((Pixels.samples p σ₀ h ht s D)) (n,i)
    exact ((a.raw r₀.kernel (K (n,i))).unweighted_entries t a.prices hν
      (show (((T n).zone ∪ box (s n))) ⊆ a.layout.leaf from Subset.rfl) x).symm
  have hu : DependsOn (Translation.weight (T n) τ) (↑(((T n).zone ∪ box (s n))) : Set Site) :=
    (Translation.weight_support _ _).mono (coe_subset.mpr subset_union_left)
  have hb := Translation.finite_mean hu he
  have hp := (h n).positive ht
  have hz : (T n).partition τ =
      (Reflect.Readout.expect (T n).base (Translation.weight (T n) τ) : ℂ) := by
    simp only [Translation.Tilt.partition,Translation.scan,hp.real,
      integral_complex_ofReal,Reflect.Readout.expect]
  rw [hz,Complex.ofReal_re]
  filter_upwards [hb.eventually (lt_mem_nhds (half_lt_self (hp.partition _)))] with i hi
  rw [mass]
  exact le_of_lt hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
