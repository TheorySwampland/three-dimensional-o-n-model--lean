module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover.Dual

/-! Repeated finite differences of the joint density can be tested
bin by bin in the original coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Qualification (amplitude)
open Plan.Scale (State)
open Stress.Fixed (Observable)
open Smoothing.Spacing (Family)
open LayerBridge.Exterior (read)
open Distance (table)

variable {ν : State} {o u : Site} {A : ℝ} {r d b s : ℕ}
open Pressure (box_mem_iff)

variable {n : ℕ} {x : Site}

theorem continuous_step (ν : State) (r d : ℕ) (o u : Site) (b : ℕ) (x : Site) :
    Continuous fun a => ((fwdDiff u)^[b] (fun z => table ν r d o z a - 1)) x := by
  induction b generalizing x with
  | zero => exact (Distance.continuous_table _ _ _ _ _).sub continuous_const
  | succ b ih =>
    simp only [Function.iterate_succ_apply', fwdDiff]
    exact (ih (x + u)).sub (ih x)

/-- The full orbit of translations stays inside the resampling box. -/
theorem integral_step (hν : IsFreeBoundaryState betaChi ν) (hu : u ∈ box s)
    (hx : x ∈ box n) (hd : n + b * s + r ≤ d)
    (σ : SpinConfiguration 2) (f : C(Pattern 2 (box r), ℝ)) :
    (∫ y, f y * ((fwdDiff u)^[b] (fun z => table ν r d o z (σ,y) - 1)) x
      ∂base ν (box r)) = ((fwdDiff u)^[b] (response o d (test ν f) σ)) x := by
  induction b generalizing x n with
  | zero =>
    have he := Prediction.gap_le.mpr ((mem_move o x).mpr hx)
    exact integral_test hν (Prediction.move_inside (by omega)) σ f
  | succ b ih =>
    have hxu : x + u ∈ box (n + s) := by
      refine (box_mem_iff ..).mpr fun i => ?_
      have h₁ := (box_mem_iff ..).mp hx i
      have h₂ := (box_mem_iff ..).mp hu i
      rw [Pi.add_apply]
      omega
    have hi (z) : Integrable (fun y =>
        f y * ((fwdDiff u)^[b] (fun w => table ν r d o w (σ,y) - 1)) z)
        (base ν (box r)) :=
      (f.continuous.mul ((continuous_step ν r d o u b z).comp
        (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    rw [Nat.succ_mul] at hd
    simp only [Function.iterate_succ_apply', fwdDiff, mul_sub]
    rw [integral_sub (hi _) (hi _), ih hxu (by omega), ih hx (by omega)]

theorem Tests.long (h : Tests ν b A) (hν : IsFreeBoundaryState betaChi ν) :
    Distance.Long ν b A := by
  intro o r d s hr hd hb u hu
  refine from_bins _ _ (continuous_step ν r d o u b 0) ?_
  intro ι _ φ hφ
  have hz : (0 : Site) ∈ box 0 := (box_mem_iff ..).mpr fun i => by simp
  rw [mul_assoc] at hb
  have he : 0 + b * s + r ≤ d := by omega
  simp_rw [integral_step hν hu hz he]
  exact h o r d s hr hd (by rwa [mul_assoc]) u hu _ (hφ.family hν)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Recover
end
