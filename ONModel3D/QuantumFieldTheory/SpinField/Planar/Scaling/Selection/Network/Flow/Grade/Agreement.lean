module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Normalize

/-! One neighborhood of the stationary zero set suffices for all ordinary words with tuned units. The low chart fixes both the physical dimension and the normalization. -/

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

open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)

variable {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

theorem chart_class (w : Family) (hw : Legal F.protect F.ratio.val w.2)
    (ht : F.Tuned w) (hp : Plain w) :
    Realizes a.drift (moment u.form w) (Mark.datum o η y.x w) := by
  refine Realizes.of_sample (y.datum w y.analytic) fun M => ?_
  exact ((u.reduced M).moment w).trans (y.plain M w hw ht hp).symm

theorem ordinary (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
      ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → Plain w →
        Mark.datum o η y.x w z = y.standard w z := by
  let L := {w : Family // Legal F.protect F.ratio.val w.2 ∧ F.Tuned w ∧ Plain w}
  let p := fun w : L => moment u.form w.val
  let f := fun w : L => Mark.datum o η y.x w.val
  let k := fun w : L => y.standard w.val
  have hx (w : L) : Realizes a.drift (p w) (f w) :=
    y.chart_class w.val w.property.1 w.property.2.1 w.property.2.2
  have hy (w : L) : Realizes a.drift (p w) (k w) :=
    y.standard_class w.val (Mark.plain_interior y.fit w.property.1 w.property.2.2)
  have ha : ∀ᶠ z in 𝓝 0, ∀ w, AnalyticAt ℝ (f w) z ∧ AnalyticAt ℝ (k w) z := by
    filter_upwards [y.analytic.eventually_analyticAt,y.standard_domain] with z hz hs w
    exact ⟨y.datum _ hz,hs _⟩
  filter_upwards [Grade.identity hi hg a.experiment.zero hx hy ha] with z h hs w hw ht hp
  exact h hs ⟨w,hw,ht,hp⟩

theorem reads (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
      (magneticExtension (y.kernel z)).IsConformal (fun _ => y.exponent z) →
      y.Reads z (y.kernel z) (y.exponent z) := by
  filter_upwards [y.ordinary hi hg] with z h hs hc
  refine ⟨rfl,fun w hw ht hp => ?_⟩
  exact (h hs w hw ht hp).trans
    (y.standard_law hc w (Mark.plain_interior y.fit hw hp))

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
