module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Transfer.Norm

/-! Only two extra exponential powers are needed for the finitely many coefficients and the differentiated coordinate map. -/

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
    {g l : Filter ℕ} {w J J' : ℕ → ℝ} {Z : ℕ → Letters (A × Tag.Bits)}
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

open Finset
local notation "θ" => fun s j => Actual.Window.direction a.R (fun _ => -(j:ℤ)) s

theorem payment {D : ℝ} {j k M : ℕ} (hD : 0 < D) (hk : k ≤ j) :
    (k+1:ℝ) * (exp j * (exp (-((M+2:ℕ):ℝ)*j)*D)) ≤ exp (-(M:ℝ)*j)*D := by
  have h : (k+1:ℝ) ≤ exp j :=
    (add_le_add (Nat.cast_le.mpr hk) le_rfl).trans (Real.add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [← mul_assoc,← mul_assoc,← Real.exp_add,← Real.exp_add]
  push_cast
  congr 2
  ring

theorem rates {j : ℕ → ℕ}
    (hw : Wide g l w J (Lag.cellScale j) C.R C.S) (hj : ∀ᶠ s in l, j s ≤ actual w J s)
    (k : ℕ) :
    ∀ᶠ s in l, ∀ i ≤ k, Lag.Panel.pullPrice (B).toBasis ((θ) s (j s)) i ≤ exp (j s) := by
  have he : Tendsto (fun s => (s,j s)) l (TreeJet.late g (actual w J)) :=
    tendsto_inf.mpr ⟨(tendsto_id.mono_right hw.sub).prodMk (Lag.cell_top hw),
      tendsto_principal.mpr hj⟩
  filter_upwards [he.eventually (Lag.Panel.late_price (B).toBasis a.response.growth k one_pos)]
    with s hs i hi
  exact (hs i hi).trans_eq (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Transfer
end
