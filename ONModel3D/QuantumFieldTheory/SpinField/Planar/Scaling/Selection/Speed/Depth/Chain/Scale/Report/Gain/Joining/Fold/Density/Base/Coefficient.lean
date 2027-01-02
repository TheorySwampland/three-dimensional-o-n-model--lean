module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Base.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Base.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Recover.Result

/-! The actual derivative and its complete sum of measured insertions agree coefficient by coefficient on one displaced row. -/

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

open Meet.Reading (positive)
variable [l.NeBot]

theorem coefficient (hb : Actual.Bridge.Calibration.Bound hν ε δ M)
    (hw : Wide g l w J (Lag.cellScale j) C.R C.S)
    (ht : ∀ᶠ s in l, j s ≤ actual w J s)
    (k b : ℕ) (i : Fin z.rank) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ L : ℕ, ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ᶠ s in l,
      ∀ {E : Finset Site}, E ⊆ box (extent b (j s)) →
      ∀ x : Modes v, ‖x‖ ≤ 1 → ∀ f : (↥E → A₀) → ℝ,
      Moment (table (layers Z s (-(j s:ℤ))) (C.samples s (-(j s:ℤ))).positive E) r 1 f →
      |coeff k (error (atLayer C J s (j s)) 0 (j s) (insertion d s (j s) i)
        x (B i) (box (cutoff j b m t s)) f)| ≤
          exp (-(L:ℝ)*j s) + exp (-(L:ℝ)*j s) := by
  obtain ⟨r₁,h₁,hcol⟩ := column d hb hw k b i
  obtain ⟨r₂,h₂,hre⟩ := Recover.result d hw ht k b
  refine ⟨max r₁ r₂,h₁.trans (le_max_left ..),fun L => ?_⟩
  obtain ⟨t₀,h₀⟩ := hcol L
  refine ⟨t₀,fun t hₜ => ?_⟩
  obtain ⟨_,hfit⟩ := fit (Scope.position hw) b m t
  have he := (Lag.cell_position hw).1
  filter_upwards [h₀ t hₜ,hre L,hfit,he.eventually (Recover.measured (p₀) k)]
    with s hpass hrec hfit hm E hs x hx f₀ hf
  have hp := (C.samples s (-(j s:ℤ))).positive
  have hleft := hrec hfit.1 hfit.2.2 hs x hx i f₀
    (weaken hp (by omega : 0 < r₂) (le_max_right ..) hf)
  have hj := jet hp (positive ((p₀).lower ((e₀) s) ((p₀).R ((e₀) s))) hβ)
    hm.1 k (by omega : 0 < r₁) hs (weaken hp (by omega) (le_max_left ..) hf)
  have hright := hpass x hx _ hj (hfit.1.trans (Nat.le_add_right _ _)) hfit.2.2
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hleft)).trans
    (add_le_add le_rfl hright)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Base
end
