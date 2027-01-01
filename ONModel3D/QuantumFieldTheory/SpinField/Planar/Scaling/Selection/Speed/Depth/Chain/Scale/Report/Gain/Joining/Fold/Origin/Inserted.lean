module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Physical

/-! The measured insertion, at a fixed depth, tends to a covariance with the conditional stationary tangent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Filter Reference MeasureTheory NonGaussian Critical
open Chain.Scale.Report.Gain.Carrier.Contact (Words model_positive)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Cap.Physical (Stationary Modes)
open Letter.Packet.Field (Model)
open Actual
open scoped Classical Topology Chain.Scale.Nearby

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ}
    {v : Model Q Δ m A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {κ : ℝ} {hκ : 0 < κ}
    {hν : IsFreeBoundaryState betaChi ν} {ε δ : ℝ} {M : ℕ} {z : Stationary v}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A}
    {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {C : Bridge.Calibration hν ε δ M z g w Z hκ r f}

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

local notation "D" => z.coordinates.detector
local notation "B" => z.setup.orthonormalBasis
local notation "X" => Modes v
local notation "p₀" => MvPowerSeries.subst z.coordinates.inverse ∘
  Letter.Center.Test.words v.estimates z.setup.dynamics.Q

variable [FiniteDimensional ℝ (Modes v)] {H : Type*} [NormedAddCommGroup H]
    {φ : Modes v → H} {sensor : Modes v → Reader A} {src : Modes v → Reference.Source}
    {c : Letter.Pattern A → ℝ} {Y₀ : (Fin z.rank → ℝ) → Chain.Scale.Nearby.TableSpace A}
    {n : ℕ} {Φ : Reference.Family v.K z.coordinates.detector φ sensor src
      (Trace.table z.setup.orthonormalBasis.toBasis c Y₀)}
    {hT : Trace.TableData z.coordinates.drift (MvPowerSeries.subst z.coordinates.inverse ∘
      Letter.Center.Test.words v.estimates z.setup.dynamics.Q) c Y₀}
    (a : C.Reading J n Φ hT)

local notation "U" => C.words J a.R

variable {L : LatticeFamily} {p : RealTest}
    (hL : IsRawField L) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν L p)
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → Modes v → Reverse.Row A (S s)}
    {P : Potential.Profile v g w Z z.coordinates.detector hκ r f S χ}
    (d : Potential.Directions P z.setup.orthonormalBasis) (mark : Fin 2 → A → ℝ)

include hL hp hQ in
theorem inserted [g.NeBot] (hl : l ≤ g) (j : ℕ) (t : List Signal.Mark)
    (ht : Positive mark t v.q) (y : X) :
    Tendsto (fun s => PowerSeries.coeff 0 (Lag.inserted d a.R U mark s j t 0 y)) l
      (𝓝 (Lag.covariance mark j t v.q (Potential.Center.observe (model_positive v) (j^2)
        (z.setup.potential ((B).toBasis.equivFunL y)).val) * Lag.units mark t v.q)) := by
  have hw : Words l (fun s => Z (move (-(j:ℤ)) s)) v.q := by
    let _ := P.W.finite
    have hm := (Reserve.move P.axis.speed P.axis.reserve (-(j:ℤ))).mono_left hl
    exact fun T x => (P.W.matching.words T x).comp hm
  simp only [Lag.inserted_zero d a.R U mark _ j t (law a _ _)]
  exact value mark j t hw ht (moving z hν hL hp hQ P d hl (-(j:ℤ))
    ((tangent a (-(j:ℤ)) y).mono_left hl) (j^2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
