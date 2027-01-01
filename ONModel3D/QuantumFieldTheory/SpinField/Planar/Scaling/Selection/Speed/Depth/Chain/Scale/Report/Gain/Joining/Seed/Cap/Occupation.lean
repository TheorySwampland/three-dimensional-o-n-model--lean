module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Tend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.ExteriorTest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Samples
import Mathlib.Tactic.Linarith

/-! Transfer the actual exterior factors across a finite magnetic
row. Their limiting argument is the original mother-scale field,
while the row sees the recentered cap. -/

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

set_option maxHeartbeats 750000 in
theorem exterior (hΔ : Stress.ConformalLaw Q Δ)
    (hg : Realization ρ.toMeasure ν.toMeasure (normalizedLaw Q) π G
      (fun i => Translation.Placement.sample hν S m L (j₀ i)))
    (ha : ∀ z ∈ Z, Follow ρ.toMeasure a H B π (shrink Δ m ∘ G) z)
    (hw : ∀ z d, w z d ∈ Set.Icc (0:ℝ) 2)
    (e : ↥(box r) ↪ ↥Z) (C : ℝ)
    (hu : Recovery.Block.Generates U (normalizedLaw Q) u)
    (R : ℕ) (v : Site) (q : Row j) :
    Tendsto (fun i => ∫ σ, flag u q (center Δ m R v (Translation.Placement.sample hν S m L (j₀ i) σ)) *
      weighted ((a i).readout H) w e C σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, flag u q (center Δ m R v ω) * weighted B w e C
        (shrink Δ m ω) ∂(normalizedLaw Q).toMeasure)) := by
  have hc := centered hΔ hg m R v
  exact exterior_test (U := fun i => flag u q ∘ center Δ m R v ∘ Translation.Placement.sample hν S m L (j₀ i))
    (V := flag u q ∘ center Δ m R v) hΔ hg ha
    (fun i => (flag_test _ _).comp (hc.measurable i))
    ((flag_test _ _).comp (center_preserving hΔ m R v).measurable)
    (discrepancy hc hu q) hw e C

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end

/-! In the actual pixel layout the exterior charge uses exactly
the tilt prices on the fixed occupied domain. The calibrated
higher rows do not change the exterior product. -/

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


def position {Z : Finset Site} (hv : ∀ i ∈ box r, v+i ∈ Z) : ↥(box r) ↪ ↥Z :=
  ⟨fun i => ⟨v+i.val,hv _ i.property⟩,
    fun _ _ h => Subtype.ext (add_left_cancel (congrArg Subtype.val h))⟩

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
include h ht in
theorem half (z : ↥(((T n).zone ∪ box (s n)))) (x : Word A m) : (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) z x ∈ Set.Icc (0:ℝ) 2 := by
  have hu := (h n).half ht z.val x
  exact ⟨le_trans (by norm_num) hu.1,hu.2.trans (by norm_num)⟩

set_option maxHeartbeats 850000 in
theorem occupied {C : ℝ} (hv : ∀ i ∈ box r, v+i ∈ (((T n).zone ∪ box (s n)))) (i : ℕ) (σ : Ω) :
    outer ((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)) (n,i) C v r σ =
      weighted ((((Pixels.samples p σ₀ h ht s D)) (n,i)).readout r₀.kernel) (((fun z : ↥(((T n).zone ∪ box (s n))) => fun b => (1+(T n).u z.val b τ).re))) (position hv) C
        (Extract.reverse m (((Profile.model (u := (Pixels.samples p σ₀ h ht s D)) hν K y)).L (n,i)) v σ) := by
  let a := ((Pixels.samples p σ₀ h ht s D)) (n,i)
  have hu : ∀ j ∈ box r, v+j ∈ a.layout.leaf := hv
  unfold outer
  split
  · exact exact_outer a (K (n,i)) (Extract.place hu) C _
  contradiction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap
end
