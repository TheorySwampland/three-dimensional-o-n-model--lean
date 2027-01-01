module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Kernel

/-! Recover the original units of every separated word from the normalized point kernel, in the stationary jet and at a conformal real point. -/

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
open Stress (magneticExtension)
open Mark (word moment)
open Joint.Detect (tiny)

theorem lifted_sample (w : Family) :
    Germ.sample a.drift M (fun z => moment (y.lifted z) w) =
      moment (u.jet M) w := by
  rw [y.lifted_word,y.pull_sample]
  simp only [moment,Short.Free.list_pins]

theorem standard_sample (w : Family) (h : Function.Injective (locations w)) :
    Germ.sample a.drift M (fun z => y.adjust w Frame.unit.2 z *
      moment (y.lifted z) (tiny w Frame.unit.2)) = moment (u.jet M) w := by
  rw [Germ.sample_mul _ _ (f := y.adjust w Frame.unit.2)
    (g := fun z => moment (y.lifted z) (tiny w Frame.unit.2))
    (y.adjust_analytic _ _ y.analytic_height) (y.physical.analytic.self_of_nhds _),
    y.lifted_sample]
  exact (y.transfer M w Frame.unit.2 h).symm

def standard (w : Family) (z : (Fin r → ℝ)) :=
  y.adjust w Frame.unit.2 z * moment (y.lifted z) (tiny w Frame.unit.2)

theorem standard_domain : ∀ᶠ z in 𝓝 0, ∀ w, AnalyticAt ℝ (y.standard w) z := by
  filter_upwards [y.analytic_height.eventually_analyticAt,y.physical.analytic] with z hz hy w
  exact (y.adjust_analytic _ _ hz).mul (hy _)

theorem standard_class (w : Family) (hw : Mark.Interior w) :
    Realizes a.drift (moment u.form w) (y.standard w) := by
  refine Realizes.of_sample (y.standard_domain.self_of_nhds w) fun M => ?_
  exact ((u.reduced M).moment w).trans (y.standard_sample M w hw.2).symm

theorem standard_law {z : (Fin r → ℝ)}
    (hc : (magneticExtension (y.kernel z)).IsConformal (fun _ => y.exponent z))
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
  rw [standard,he,law_entry (K := y.kernel z) hc,ite_eq_left hx,hK]

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
