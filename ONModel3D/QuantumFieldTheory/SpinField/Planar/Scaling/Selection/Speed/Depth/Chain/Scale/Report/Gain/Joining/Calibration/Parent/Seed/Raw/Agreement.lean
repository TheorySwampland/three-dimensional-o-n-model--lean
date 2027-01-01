module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Untuned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Exchange

/-! Identify all legal ordinary readings with the ordered kernel on the entire real zero set near the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short (units locations)
open Letter.Period.Separated (residue residue_project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Letter.Packet.Field.Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} {u : Short.Free.Fields a α}
    {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {η : Wide}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Critical.Interaction (Kernel)
open Equator.Rigid (normalizedKernel)
open QFTInfra.Foundation (Config)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment (Exchangeable)
open Mark (word moment)
open Joint.Detect (tiny)

open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)

variable {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

theorem raw_standard {z : (Fin r → ℝ)}
    (hc : Exchangeable (y.kernel z))
    (w : Family) (hw : Mark.Interior w) :
    y.standard w z = moment (law (y.kernel z) (y.exponent z)) w := by
  have hx : Function.Injective (locations w) := hw.2
  have he : y.adjust w Frame.unit.2 z = units (fun x => x^y.exponent z) w := by
    simp only [adjust,show Frame.unit.2.val = 1 from rfl,div_one,units]
  have hK : y.kernel z w.1 (fun i => (w.2 i).pin.2.2) (locations w) =
      moment (y.lifted z) (tiny w Frame.unit.2) := by
    unfold kernel
    rw [ite_eq_left hx]
    rfl
  rw [standard,he,Raw.law_entry hc,ite_eq_left hx,hK]

theorem raw_reads (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
      y.Reads z (y.kernel z) (y.exponent z) := by
  filter_upwards [y.ordinary hi hg] with z h hs
  refine ⟨rfl,fun w hw ht hp => ?_⟩
  exact (h hs w hw ht hp).trans
    (y.raw_standard (y.exchangeable z) w (Mark.plain_interior y.fit hw hp))

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
