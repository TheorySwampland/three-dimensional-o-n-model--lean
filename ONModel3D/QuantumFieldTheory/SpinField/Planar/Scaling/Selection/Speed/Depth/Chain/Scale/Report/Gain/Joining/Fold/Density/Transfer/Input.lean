module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Window

/-! The local and moving formulations use identical moment tests, supports and quantifier order. In each case one cutoff works for all cylinders in the stated box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer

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
    {g l : Filter ℕ} [g.NeBot] {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
    {r : Route (A × Tag.Bits) (Recovery.Letter.Word (A × Tag.Bits) m)}
    {f : ℕ → Update.Layers (A × Tag.Bits)}
    {C : Bridge.Calibration hν ε δ M z g w Z hβ r f}
    [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader (A × Tag.Bits)} {src : Modes v → Reference.Source}
    {c₀ : Letter.Pattern (A × Tag.Bits) → ℝ}
    {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace (A × Tag.Bits)}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c₀ Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c₀ Y₀}
    (a : C.Reading J n Φ hT)
    (d : Potential.Directions (Potential.Exact.profile C) z.setup.orthonormalBasis)

open WordJet
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Actual.Ancestor.Horizon (Wide)
open Meet.Taylor (table)
open Real (exp)

set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1024

local notation "B" => z.setup.orthonormalBasis
local notation "U" => C.words J a.R
local notation "A₀" => A × Tag.Bits

def AtBase (l : Filter ℕ) (J : ℕ → ℝ) (j : ℕ → ℕ) :=
  ∀ k b : ℕ, ∃ r : ℕ, 2 ≤ r ∧ ∀ M : ℕ, ∃ L : ℕ, ∀ᶠ s in l,
    ∃ N : ℕ, extent b (j s) ≤ N ∧ N ≤ extent L (j s) ∧
    ∀ {S : Finset Site}, S ⊆ box (extent b (j s)) →
    ∀ x : Modes v, ‖x‖ ≤ 1 → ∀ i : Fin z.rank,
    ∀ f : (↥S → A₀) → ℝ, ∀ D > (0:ℝ),
    Moment (table (layers Z s (-(j s:ℤ))) (C.samples s (-(j s:ℤ))).positive S) r D f →
      testNorm k 1 (Density.error (atLayer C J s (j s)) 0 (j s) (insertion d s (j s) i)
        x (B i) (box N) f) ≤ exp (-(M:ℝ)*j s)*D

def Applied (l : Filter ℕ) (j : ℕ → ℕ) :=
  ∀ k b : ℕ, ∃ r : ℕ, 2 ≤ r ∧ ∀ M : ℕ, ∃ L : ℕ, ∀ᶠ s in l,
    ∃ N : ℕ, extent b (j s) ≤ N ∧ N ≤ extent L (j s) ∧
    ∀ {S : Finset Site}, S ⊆ box (extent b (j s)) →
    ∀ x y : Modes v, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ f : (↥S → A₀) → ℝ, ∀ D > (0:ℝ),
    Moment (table (layers Z s (-(j s:ℤ))) (C.samples s (-(j s:ℤ))).positive S) r D f →
      testNorm k 1 (Density.error U s (j s) (Lag.charge d a.R s (j s))
        x y (box N) f) ≤ exp (-(M:ℝ)*j s)*D

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
