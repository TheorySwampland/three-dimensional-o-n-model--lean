module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Calibrated
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The actual two-site reference of the inserted word is positive. Its inverse square root costs at most a fixed multiple of the integer separation. -/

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

theorem axis_ratio (hl : 1 ≤ l) (D : ℕ) :
    (axisRadius D (width l):ℝ)/l ≤ 3*D := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hl)]
  exact_mod_cast (show axisRadius D (width l) ≤ 3*D*l by
    have hv : width l ≤ 3*l := by unfold width; omega
    rw [mul_comm 3,mul_assoc]
    exact Nat.mul_le_mul (Nat.div_le_self ..) hv)

variable {ζ : ℝ}

theorem reference (hν : IsFreeBoundaryState betaChi ν)
    (hf : Magnet.Correct ν ψ e ξ κ) (hζ : 0 < ζ) :
    ∃ L₀ ≥ 1, ∃ D₀ ≥ 1, ∃ M ≥ (1:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {L : ℕ} {P : Sensor (A × Tag.Bits) 0 L}
        {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {v : Letters (A × Tag.Bits)},
      L₀ ≤ L → Exchange.Reads ν ψ e ξ κ γ P v → ∀ D ≥ D₀,
        let f := fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
        let u := Meet.Mixing.mean v (Lag.pairSites D) (Lag.pairTest f D)
        0 < u ∧ (√u)⁻¹ ≤ M*D := by
  obtain ⟨L₀,hL,R₀,B,hB,β,_,h⟩ := calibration hν hf
  let D₀ := max 409600 ⌈R₀⌉₊
  let M := max 1 (ζ⁻¹*(B*3))
  have hd : 409600 ≤ D₀ := le_max_left ..
  refine ⟨L₀,hL,D₀,by omega,M,le_max_left ..,?_⟩
  intro A _ _ _ L P γ v hl hp D hD f u
  have hD' : 0 < D := by omega
  let r : Spacing := ⟨(D:ℝ),Nat.cast_pos.mpr hD'⟩
  obtain ⟨q,hq⟩ := reciprocal_range (hd.trans hD) (r := r) rfl L
  have hr : R₀ ≤ r.val :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hD))
  have hu := h P hl hp.admissible hr hq
  have he : u = ζ^2 * mass ν P D := measured_pair hp hD' ζ
  rw [he,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hζ.le,mul_inv]
  refine ⟨mul_pos (pow_pos hζ _) hu.positive,?_⟩
  refine (mul_le_mul_of_nonneg_left (hu.upper.trans (mul_le_mul_of_nonneg_left
    (axis_ratio (hL.trans hl) D) (zero_le_one.trans hB))) (inv_pos.mpr hζ).le).trans ?_
  rw [← mul_assoc B,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore.Terminal
end
