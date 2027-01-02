module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Injective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Word

/-! Choose the corrected dual once for the actual physical source. The correction commutes with every signed spatial symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair

open Finset Filter Acceleration Network Network.Flow
open Network.Eliminate (low)
open Calibration.High (Supply)
open Acceleration.Menu (Column Signal)
open Recovery.Letter (Word)
open Acceleration.Support (Space)
open Precision.Chart.Child (word clearance)
open Scaling.Selection.Letter.Period.Magnetic.Report (vacuum colors Grading)
open Scaling.Selection.Letter.Period.Magnetic.Initial.Place (Substitute)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u H δ C T σ : ℝ}
    [FiniteDimensional ℝ (low Q Δ p)] {η θ : Wide}
    {M a m ℓ j i b k : ℕ} {A : Type} [Fintype A]
    {X₀ : Supply κ Q Δ p d u η}
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}

local notation "r₀" => Subtype.val (Slot.scale X₀.F ℓ)
local notation "E₀" => Space X₀.F (r₀/2) r₀ {0}

variable (z : Column X₀ s h hw (Slot.scale X₀.F ℓ).val m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u (Slot.scale X₀.F ℓ).val H δ m a)
    (D : Grading X₀.F m)
    (hv : (Slot.scale X₀.F ℓ).val/2 < 1/2)
    (hY : ∑ a, s.input b a = vacuum X₀.F u θ)
    (hi : Scaling.Selection.Letter.Period.Magnetic.Initial.Place.Invariant X₀.F
      (Flow.value X₀.F.cost X₀.F.period_pos X₀.o θ.width))

local notation "Q₀" => Precision.Chart.Child.word ℓ D h.upper h.fit.one θ (s.input b)

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 200000

open Recovery.Letter.Restart.Symmetry (Group3)
open Carrier.Spin (carryWord)

include hi hv hY in
theorem physical_selection
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hl : Substitute h X₀.o s.R)
    (hgap : ∀ c, clearance X₀.F r₀ m j i (X₀.F.ends.inner c))
    (he : r₀/(width m:ℝ)*X₀.F.ratio.val^k = (Slot.scale X₀.F i).val) (hk : k ≠ 0)
    (sp : Flow.Spectrum Q Δ) (ρ : Group3 →* Equiv.Perm A)
    (heq : Turn.Equivariant sp X₀ z ρ)
    (hs : Calibration.Symmetry.Spatial.Strong ρ θ (s.input b)) :
    ∃ R : Word A m → low Q Δ p, Dual z.Y.probe R ∧ ∀ d w,
      Turn.Paired θ d ((columns z g Q₀ R).column w)
        ((columns z g Q₀ R).column (carryWord ρ d m w)) :=
  select Q₀ sp ρ heq
    (Precision.Seed.Bare.Rooted.separating X₀ z D hi hv hY hz hl hgap he hk)
    (Calibration.Parent.Seed.word h.fit.one h.upper ℓ D hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
