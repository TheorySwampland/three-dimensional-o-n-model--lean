module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Velocity

/-! The full lattice response of each stationary cylinder along a real jet, tested after differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (raw)

def event (v : Model Q Δ m A) (t : Letter.Pattern A) : regular v.fixed :=
  (LocalTest.label (hk := v.fixed)).mark t.1 t.2 (unitTest v.estimates)

variable (w : Neutral s) {n : ℕ} (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n) (L : Dual ℝ (Jet ℂ n))

set_option maxHeartbeats 1200000 in
def contribution (t : Letter.Pattern A) (y : Site) : ℝ :=
  ∑ j : Fin r, Selection.Return.Local.Response.weigh a M (Selection.Return.Local.Response.lower a M ψ) L (u j)
    (a.eval M (Selection.Return.Local.Pair.raw s y (embed (event v t)) (w.centered j)))

set_option maxHeartbeats 1200000 in
theorem full (hu : Selection.Return.Local.Response.Moves a M w ψ u) (t : Letter.Pattern A) :
    HasSum (contribution a M w ψ u L t)
      (L (RealJet.dot n (ψ (a.eval M (Letter.Center.Test.words v.estimates s.dynamics.Q t))))) := by
  have hf := hu.law L (embed (event v t))
  simp only [seriesPartial_embed,map_zero,sum_const_zero,sub_zero] at hf
  exact hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
