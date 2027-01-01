module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Adjustment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Physical

/-! Lift all actual magnetic words to one family of functionals, sharing the same complex force ideal and real neighborhood. -/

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
local notation "X" => (Fin r → ℝ)
local notation "β" => (width m:ℝ)

namespace Survey

variable (y : Survey u o η) (M : ℕ)

local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "τ" => Mark.Trace.jet a.drift M
local notation "J" => Letter.Period.Separated.Quotient a.drift M

open Short.Free (Fields list_pins pins)
open Mark (Leg word moment)
open Mark.Source (list)
open Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)

def lifted (z : X) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional fun m : Multiset Leg => y.pull (list id m) z

theorem lifted_word (w : Family) :
    (fun z => moment (y.lifted z) w) = y.pull (list id (pins w)) := by
  funext z
  rw [moment,lifted,Mark.word,functional_finset]
  rfl

theorem physical : Physical a.drift u.form y.lifted := by
  constructor
  · intro w
    rw [y.lifted_word]
    refine Realizes.of_sample (y.pull_analytic _ y.analytic y.analytic_height) (fun M => ?_)
    rw [y.pull_sample M]
    simp only [moment,list_pins]
    exact (u.reduced M).moment w
  filter_upwards [y.analytic.eventually_analyticAt,y.analytic_height.eventually_analyticAt]
    with z hz hd w
  rw [y.lifted_word]
  exact y.pull_analytic _ hz hd

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
