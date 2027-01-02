module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Column.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Spatial.Injective
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Visit.Exterior

/-! Every admissible exterior magnetic probe reads a repaired microscopic column exactly as the original word. -/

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

open Precision.Chart.Child (against magnetic_cover)
open Acceleration.Support (toSlot)

include hi hY in
theorem respects
    (hz : Mark.Orbit.project (colors s.mark (s.input b)) = colors s.mark (s.input b))
    (hl : Substitute h X₀.o s.R)
    (hgap : ∀ c, clearance X₀.F r₀ m j i (X₀.F.ends.inner c))
    (he : r₀/(width m:ℝ)*X₀.F.ratio.val^k = (Slot.scale X₀.F i).val) (hk : k ≠ 0)
    (R : Word A m → low Q Δ p) (w : Word A m) :
    Precision.Visit.Same θ X₀.o h.fit.one hv (toSlot r₀ ((columns z g Q₀ R).column w))
      (toSlot r₀ (Q₀ w)) := by
  intro W hW
  have hW' : Calibration.Symmetry.Cube.Cover X₀.F (r₀/2) W :=
    ⟨hW.valid,fun i => .inl (hW.outside i)⟩
  let O := against ℓ h.fit.one θ X₀.o hv W
  have hm (c) := magnetic_cover ℓ D θ s X₀.o hi hv hW' h z.size
    (z.fits c) (hgap c) he hk hl hY hz
  have hO : Compatible z.Y.probe z.source Q₀ O := z.test (fun w => O (Q₀ w)) O hm
  exact hO.same R w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Repair
end
