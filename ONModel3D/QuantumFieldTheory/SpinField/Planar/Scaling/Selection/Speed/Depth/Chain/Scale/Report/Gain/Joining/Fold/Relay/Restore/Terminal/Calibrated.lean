module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Measured
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A single reference threshold gives both a linear upper price for the inverse square root and the local second moments needed by a displaced mixed pair. -/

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
    {P : Sensor (A × Tag.Bits) 0 l} {i : Fin 2}

open Recovery.Layer.Band.Tree (combine width_combine one)
open Recovery.Letter.Restart (Repeated)
open Recovery.Letter.Restart.Symmetry (Group3)
open TreeJet (Model Measured)
open Survey (axis)

structure Calibrated (hν : IsFreeBoundaryState betaChi ν) (P : Sensor (A × Tag.Bits) 0 l)
    (D n : ℕ) (q : Spacing) (B η : ℝ) : Prop where
  positive : 0 < mass ν P D
  upper : (√(mass ν P D))⁻¹ ≤ B * ((n:ℝ)/l)
  near : ∀ x ∈ box (10*width l), ∀ i,
    Cube.Good n (predict n (trueLeg hν q x i)) B ∧
    Cube.Good n (predict n (raw ν P D i) - predict n (trueLeg hν q x i)) (B*η)

theorem calibration (hν : IsFreeBoundaryState betaChi ν)
    (hf : Magnet.Correct ν ψ e ξ κ) :
    ∃ L₀ ≥ 1, ∃ R₀ : ℝ, ∃ B ≥ (1:ℝ), ∃ β > (0:ℝ),
      ∀ {A : Type} [Fintype A] {l : ℕ} (P : Sensor (A × Tag.Bits) 0 l),
      L₀ ≤ l → Chain.Admissible ν ψ e ξ κ P →
      ∀ {r q : Spacing} {n D : ℕ}, R₀ ≤ r.val → Ranges r q l n D 65 →
        Calibrated hν P D n q B (r.val^(-β)) := by
  obtain ⟨α,hα,B,hB,d,hd,ht⟩ := Magnet.uniform hν Current.bounded_twist hf 65
  obtain ⟨C,hC,hc⟩ := Cube.cost hν Current.bounded_twist
  let β := min (α/2) (1/4)
  have hβ : 0 < β := by unfold β; positivity
  have h₀ : 2*β ≤ α := by linarith only [show β ≤ α/2 from min_le_left ..]
  have h₁ : 4*β ≤ 1 := by linarith only [show β ≤ 1/4 from min_le_right ..]
  obtain ⟨R₀,hR⟩ := eventually_atTop.1 (later hβ d (Magnet.loss C B) 2)
  have he := Magnet.budget_le hC hB
  refine ⟨d,hd,R₀,Magnet.budget C B,hB.trans he,β,hβ,?_⟩
  intro A _ l P hl hp r q n D hu hr
  obtain ⟨hr₀,hr₁,hr₂,hr₃⟩ := hR r.val hu
  obtain ⟨hn,hx⟩ := smaller hr₂ hr₁ hr.wide
  have hl' : l ≤ n := (Nat.le_mul_of_pos_left _ hd).trans hn
  have hn' : 1 ≤ n := (hd.trans hl).trans hl'
  obtain ⟨ha,hb⟩ := decay hr₀ hn' hr.wide hβ h₀ h₁
  have hη : 0 ≤ r.val^(-β) := Real.rpow_nonneg r.property.le _
  have hη' : r.val^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr₀ (neg_nonpos.mpr hβ.le)
  have h := ht P hl hp hn hx hr.mesh hr.high ha hb
  obtain ⟨hu',hm,hg⟩ := h.restore hc hC hB hn' hx hl' hr.left hr.adjacent
    hη hη' hr₃ (hp.1.vector.continuous _) (hp.1.vector.support _) (rfl : mass ν P D = _)
  refine ⟨hu',hm.trans (mul_le_mul_of_nonneg_right he (by positivity)),fun x hx i => ?_⟩
  rw [raw,Magnet.scaled]
  exact hg x hx i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
