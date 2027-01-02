module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Reference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The original mass comparison only needs a sufficiently large
separation in sensor cells. There is no exponential lower cutoff. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Filter Finset Real Reference NonGaussian Recovery.Letter
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {ν : State} {ψ : RealTest} {e : Tag.Gain} {ξ τ ζ : ℝ}

set_option maxHeartbeats 1400000 in
theorem lower (hν : IsFreeBoundaryState betaChi ν) (hf : Magnet.Correct ν ψ e ξ τ)
    (hζ : 0 < ζ) :
    ∃ L₀ ≥ 1, ∃ n₀ ≥ 1, ∃ M ≥ (1:ℝ),
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {L : ℕ} {P : Sensor (A × Tag.Bits) 0 L}
        {γ : Group3 →* Equiv.Perm (A × Tag.Bits)} {q : Letters (A × Tag.Bits)},
      L₀ ≤ L → Exchange.Reads ν ψ e ξ τ γ P q → ∀ n ≥ n₀,
        let f := fun i (z : A × Tag.Bits) => ζ * Tag.mark i z
        Equator.Window.Ramp.Budget.Plan.Scale.leg ν (n*width L) ≤
          M * √(cash f q n) * Equator.Window.Ramp.Budget.Plan.Scale.leg ν L := by
  obtain ⟨a,ha,L₀,hL,M,_,H,_,hs⟩ :=
    Magnet.sensor_lower hν Current.bounded_twist hf 65 (by norm_num)
  let β := min (a/2) (1/4)
  have hβ : 0 < β := by unfold β; positivity
  have h₁ : 2*β ≤ a := by linarith only [show β ≤ a/2 from min_le_left ..]
  have h₂ : 4*β ≤ 1 := by linarith only [show β ≤ 1/4 from min_le_right ..]
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Restore.Terminal.later hβ L₀ H 2)
  refine ⟨L₀,hL,max 409600 ⌈R⌉₊,by omega,max 1 (M/ζ),le_max_left ..,?_⟩
  intro A _ _ _ L P γ q hl hp n hn f
  have hn' : 0 < n := by omega
  let r : Spacing := ⟨(n:ℝ),Nat.cast_pos.mpr hn'⟩
  obtain ⟨v,hr⟩ := Restore.Terminal.reciprocal_range (le_trans (le_max_left ..) hn) (r := r) rfl L
  have hu : R ≤ r.val := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right ..).trans hn))
  obtain ⟨h₀,h₃,h₄,h₅⟩ := hR r.val hu
  obtain ⟨he,hg⟩ := Restore.Terminal.smaller h₄ h₃ hr.wide
  have hd := Restore.Terminal.decay h₀ (by have := width_pos L; omega) hr.wide hβ h₁ h₂
  have hη : r.val^(-β) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h₀ (neg_nonpos.mpr hβ.le)
  have ht := hs P hl hp.admissible he hr.left hr.right hd.1 hη h₅
  have hc : cash f q n = ζ^2 * Restore.Terminal.mass ν P n :=
    Restore.Terminal.measured_pair hp hn' ζ
  rw [hc,sqrt_mul (sq_nonneg _),sqrt_sq hζ.le]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ (leg_pos hν L).le)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hζ).mp (le_max_right ..)) (sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
