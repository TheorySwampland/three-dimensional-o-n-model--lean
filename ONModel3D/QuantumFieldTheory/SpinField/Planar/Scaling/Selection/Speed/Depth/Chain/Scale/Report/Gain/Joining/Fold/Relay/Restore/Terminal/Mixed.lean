module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.PairRange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Mixed

/-! Charge the displaced mixed pair by the two local calibration errors, with the fine axial reference fixing its sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal

set_option maxHeartbeats 1400000

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos center)
open Reference Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open Real Filter Finset
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : State} {hν : IsFreeBoundaryState betaChi ν}
    {m N j d k n L l u D : ℕ} {p x y : Site}
    {a : Signal.Mark} {ρ q r τ R : Spacing}
    {B C M α β δ η K : ℝ}

open StatisticalMechanics
open Stress.Fixed.Gap.Report (Test)
open WallGate.Door (predict)
open Equator.Rigid (axialUnit)
open Equator.Window.Ramp.Budget.Trial.Relay (FirstRate)

variable {A : Type} [Fintype A] {ψ : RealTest} {e : Tag.Gain} {ξ κ W H : ℝ}
    {P : Sensor (A × Tag.Bits) 0 L} {i : Fin 2}

open Recovery.Layer.Band.Tree (combine width_combine one)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Model Measured)
open Survey (axis)

variable {Q : Sensor (A × Tag.Bits) 0 (combine m L)} {E : ℕ}
local notation "W₀" => width (combine m L)
local notation "N₀" => axisRadius D W₀

theorem mixed (hν : IsFreeBoundaryState betaChi ν)
    (hc : Cube.Cost ν C) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (he : 0 ≤ η) (hu : η ≤ 1)
    (hP : Chain.Admissible ν ψ e ξ κ P) (hQ : Chain.Admissible ν ψ e ξ κ Q)
    (hD : 409600 ≤ D) (hl : width m*D ≤ E) (hE : E < width m*(D+1))
    (hm : meshRadius q = E * width L)
    (h₁ : 16*N₀ ≤ E*width L) (h₂ : 16*N₀ ≤ D*W₀)
    (hp : Calibrated hν P E N₀ q B η) (hq : Calibrated hν Q D N₀ q B η)
    (hx : ‖x‖ ≤ 2*(width m:ℝ)) (i : Fin 2) :
    |(∫ σ, raw ν P E i (StatisticalMechanics.shift (width L • x) σ) *
        raw ν Q D i (StatisticalMechanics.shift (axis (D*W₀)) σ) ∂ν.toMeasure)-1| ≤
        3*(C*B)^2*η := by
  obtain ⟨ha,hb⟩ := broad hD m L
  obtain ⟨hs,hd⟩ := Exchange.location hx hl hE hm hb h₂ h₁
  have hn : 1 ≤ N₀ := by have := width_pos L; omega
  obtain ⟨hf,hf'⟩ := hp.near 0 (WallGate.origin_mem _) i
  obtain ⟨hg,hg'⟩ := hq.near _ hs i
  have hy := Exchange.point (axialUnit hν q).val i (WallGate.origin_mem N₀)
  have hz := Exchange.point (axialUnit hν q).val i (Critical.Cut.box_subset hb hs)
  exact Exchange.mixed_bound hν hc hC hB he hu hn hn hd
    (continuous_const.smul (hP.1.vector.continuous i))
    (Exchange.scaled_support (hP.1.vector.support i) ha (√(mass ν P E))⁻¹)
    (continuous_const.smul (hQ.1.vector.continuous i))
    (Exchange.scaled_support (hQ.1.vector.support i) hb (√(mass ν Q D))⁻¹)
    hy.1 hy.2 hz.1 hz.2 hf hg hf' hg'
    (Exchange.normalized hν (width L • x) (axis (D*W₀)) q i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
