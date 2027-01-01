module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Normalize
import Mathlib.Tactic.FinCases

/-! The same stationary locus has exactly unit amplitude on the first coordinate axis. -/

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

open Axis.Mixed (unitPair unitPair_injective)
open Letter.Stationary (Generates)
open UniqueCFT.Rigidity.Arc (complexSeries)

theorem sample_axis :
    Germ.sample a.drift M (fun z => y.kernel z 2 ![0,0] unitPair) = 1 := by
  have hx : raw ![0,0] unitPair = Frame.couple Frame.unit.2 Frame.unit.2 := by
    refine Sigma.ext rfl (heq_of_eq (funext fun i => ?_))
    change Fin 2 at i
    fin_cases i <;> rfl
  simp only [kernel,ite_eq_left unitPair_injective]
  rw [y.lifted_sample M]
  change Mark.moment («J» := J) (u.jet M) (raw (n := 2) ![0,0] unitPair) = (1:J)
  rw [hx,Short.Free.Fields.jet,
    u.couple M _ (u.projected M),show Frame.unit.2.val = 1 from rfl,
    u.charge_one,map_one]
  exact one_mul (1:J)

variable {σ : Type} [Fintype σ] {g : σ → (Fin r → ℝ) → ℝ}

theorem amplitude (hi : Generates (fun i => complexSeries (Fin r) (a.drift i)) g)
    (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∀ᶠ z in 𝓝 0, (fun j => g j z) = 0 →
      y.kernel z 2 ![0,0] ![0,Pi.single 0 1] = 1 := by
  let f := fun z => y.kernel z 2 ![0,0] unitPair
  have hx : Realizes a.drift (algebraMap ℝ _ 1) f := by
    refine Realizes.of_sample (y.kernel_domain.self_of_nhds _ _ _) fun M => ?_
    rw [map_one,map_one]
    exact (y.sample_axis M).symm
  have h := Grade.identity hi hg a.experiment.zero
    (x := fun _ : Unit => f) (Y := fun _ => algebraMap ℝ _ 1) (y := fun _ _ => 1)
    (fun _ => hx) (fun _ => Realizes.constant _ 1)
    (hx.1.eventually_analyticAt.mono fun _ hz _ => ⟨hz,analyticAt_const⟩)
  exact h.mono fun _ hz hh => hz hh ()

end Survey

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
