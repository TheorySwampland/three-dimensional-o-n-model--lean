module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Base.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Pass.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Scope.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Native
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Direction.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Threshold

/-! Evaluate the full telescoping estimate on the measured orbit of one basis direction, before taking the finite maximum over directions and orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base

open Critical Reference NonGaussian Filter Asymptotics
open Chain.Scale.Report (layers)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual Network Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Weight (actual)
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace (A × Tag.Bits)] [DiscreteTopology (A × Tag.Bits)] [BorelSpace (A × Tag.Bits)]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m (A × Tag.Bits)} {ν : Collision.State}
    {β : ℝ} {hβ : 0 < β}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {j : ℕ → ℕ}
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Meet.Reading (project)
open Real (exp)
open PowerSeries (coeff)
open Density.Transfer (insertion atLayer extent)
open Potential.Cell (value)
open Potential.Center (corrected)

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "A₀" => A × Tag.Bits
local notation "e₀" => fun s => Depth.move (-(j s:ℤ)) s
local notation "p₀" => Potential.Exact.profile C

open Actual.Ancestor (BoundedJet)
open Meet.Reading (positive)
open WordJet (Direction)

omit [FiniteDimensional ℝ (Modes v)] in
theorem column (hb : Actual.Bridge.Calibration.Bound hν ε δ M)
    (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (k b : ℕ) (i : Fin z.rank) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ L : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ᶠ s in l,
      let u := (e₀) s
      let N₀ := cutoff j b m t s
      ∀ x, ‖x‖ ≤ 1 → ∀ f : Recovery.Letter.Word A₀ (extent b (j s)) → Direction,
        BoundedJet (table ((p₀).q u ((p₀).R u))
          (positive ((p₀).lower u ((p₀).R u)) hβ) (box (extent b (j s)))) k r 1 f →
        ∀ (hv : extent b (j s) ≤ N₀+j s^2) (hn : N₀+j s^2 ≤ C.S u),
        |Pass.origin hβ (p₀).lower (p₀).F (d.T i) (corrected hβ (p₀).lower (p₀).F (d.V i))
          u x ((p₀).R u) (j s^2) k f N₀ hv hn| ≤ exp (-(L:ℝ)*j s) := by
  have he := (Lag.cell_position hw).1
  have hW := Scope.position hw
  have hr := Scope.series (p₀).series he
  have hcol := Scope.column (d.solved i) he
  have h := Pass.front hr hcol hb.physical (he.eventually (C.steps le_rfl))
    hν hb.decay (he.eventually (C.geometry.windows.lower (hb.level.trans (le_max_left ..))))
    C.omitted C.positive (Ancestor.Spatial.supported hν).choose_spec.2 hb.spatial
    (p₀).shield (he.eventually (p₀).displayed) hW k b
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun L => ?_⟩
  obtain ⟨t₀,h₀⟩ := h L
  refine ⟨t₀,fun t ht => ?_⟩
  filter_upwards [h₀ t ht] with s hs
  dsimp only at hs
  rw [radius_eq j b s,radius_eq j (b+4) s] at hs
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base
end
