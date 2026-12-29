module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Measured
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Entropy of the angle record in one free cube

Let the digit depth grow in a fixed cube. The comparison error is
exponentially small in the depth, while the number of digit patterns
enters only through its logarithm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume

open Filter MeasureTheory
open scoped Topology

open UniqueCFT.Entropy
open Plane (layer data sample record)

variable {n : ℕ} {Z A B : Finset Sweep.Site} {T : Finset Site} {V : ℝ}

theorem defect_eq (n k : ℕ) :
    defect n k = Real.exp (9 * (rate n * (2 * Real.pi)) * (1/2:ℝ)^k) - 1 := by
  rw [defect,width]
  exact congrArg (fun r => Real.exp r - 1) (by ring)

/-- One inequality for all levels. The last term is the mean excess of
the logarithm of the kernel over the level. -/
theorem record_bound (c : Cut n Z A B T) (hV : 0 ≤ V) :
    record n Z A ≤ 9 * V * min 1 (cmi (sample n) (flat Z) (flat A) (flat B)) +
      17 * Real.exp (-V) + 16 * (cube n).expect (above n Z A B T V) := by
  refine le_of_tendsto_of_tendsto' (Plane.tendsto_stage n Z A)
    (Amplitude.Schmidt.level_limit (9 * (rate n * (2 * Real.pi))) V
      (cmi (sample n) (flat Z) (flat A) (flat B)) A.card ((cube n).expect (above n Z A B T V)))
    fun k => ?_
  have h := stage_bound c hV k
  rwa [defect_eq] at h

theorem inside_flat (c : Cut n Z A B T) :
    flat Z ⊆ box n ∧ flat A ⊆ box n ∧ flat B ⊆ box n := by
  have h := box_layer c
  exact ⟨(by grind : flat Z ⊆ flat Z ∪ flat A ∪ flat B).trans h,
    (by grind : flat A ⊆ flat Z ∪ flat A ∪ flat B).trans h,
    (by grind : flat B ⊆ flat Z ∪ flat A ∪ flat B).trans h⟩

theorem ends_record (c : Cut n Z A B T) : Disjoint (flat A ∪ flat B) T :=
  Finset.disjoint_union_left.mpr (record_apart c).2

/-- The mean logarithm of the kernel, up to a universal constant for
the negative parts of the two information densities. -/
theorem expect_above (c : Cut n Z A B T) : (cube n).expect (above n Z A B T 0) ≤
    cmi (sample n) (flat Z) (flat A) (flat B) / 2 +
      cmi (sample n) (flat Z) (flat A ∪ flat B) T + 3/2 := by
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  let w := cube n
  let f := w.info (flat Z ∪ flat A) (flat Z ∪ flat B)
  let g := w.info (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T)
  have cf : Continuous f := w.continuous_info _ _
  have cg : Continuous g := w.continuous_info _ _
  have nf : Continuous fun σ => max 0 (-f σ) := continuous_const.max cf.neg
  have ng : Continuous fun σ => max 0 (-g σ) := continuous_const.max cg.neg
  have h := w.expect_mono (F := above n Z A B T 0)
    (G := fun σ => (1/2 * f σ + g σ) + (1/2 * max 0 (-f σ) + max 0 (-g σ)))
    (continuous_above 0) (((continuous_const.mul cf).add cg).add ((continuous_const.mul nf).add ng))
    fun σ => by
      have h₁ := le_max_left 0 (-f σ)
      have h₂ := le_max_right 0 (-f σ)
      have h₃ := le_max_left 0 (-g σ)
      have h₄ := le_max_right 0 (-g σ)
      rw [above,log_kernel c]
      change max 0 (f σ / 2 + g σ - 0) ≤ _
      exact max_le (by linarith) (by linarith)
  have e₁ := w.expect_add (F := fun σ => 1/2 * f σ + g σ)
    (G := fun σ => 1/2 * max 0 (-f σ) + max 0 (-g σ))
    ((continuous_const.mul cf).add cg) ((continuous_const.mul nf).add ng)
  have e₂ := w.expect_add (F := fun σ => 1/2 * f σ) (G := g) (continuous_const.mul cf) cg
  have e₃ := w.expect_add (F := fun σ => 1/2 * max 0 (-f σ)) (G := fun σ => max 0 (-g σ))
    (continuous_const.mul nf) ng
  rw [e₁,e₂,e₃,w.expect_const_mul,w.expect_const_mul] at h
  have h₁ := w.expect_negative (flat Z ∪ flat A) (flat Z ∪ flat B)
  have h₂ := w.expect_negative (flat Z ∪ (flat A ∪ flat B)) (flat Z ∪ T)
  rw [cmi_eq hz ha hb (ends_disjoint c),
    cmi_eq hz (Finset.union_subset ha hb) c.inside (ends_record c)]
  change (cube n).expect (above n Z A B T 0) ≤ w.expect f / 2 + w.expect g + 3/2
  change w.expect (fun σ => max 0 (-f σ)) ≤ 1 at h₁
  change w.expect (fun σ => max 0 (-g σ)) ≤ 1 at h₂
  linarith

end Volume

open UniqueCFT.Entropy Volume in
/-- The averaged entropy after reading any planar set of angles is
bounded by two classical informations. -/
theorem amplitude_bound : Amplitude := by
  refine ⟨41,by norm_num,fun n Z A B T c => ?_⟩
  obtain ⟨hz,ha,hb⟩ := inside_flat c
  have h := record_bound c le_rfl
  have h₁ := expect_above c
  have h₂ := cmi_nonneg hz ha hb (ends_disjoint c)
  have h₃ := cmi_nonneg hz (Finset.union_subset ha hb) c.inside (ends_record c)
  rw [mul_zero,zero_mul,zero_add,neg_zero,Real.exp_zero,mul_one] at h
  linarith

namespace Volume

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Volume
end
