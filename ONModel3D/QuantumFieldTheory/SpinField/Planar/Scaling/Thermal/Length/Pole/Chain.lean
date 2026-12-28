module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Rate

/-! The same finite-volume chain works with any number of steps.
Send the ambient volume to infinity for each fixed length before
reading the axial mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open Filter StatisticalMechanics PhaseDiagram NonGaussian
open Critical.Drop (axial)
open Thermal.Ring
open Stress.Fixed.Construction.WallGate (ExteriorPin)

def loss (C : ℝ) : ℝ := patches 40 ^ 2 * C

theorem loss_pos {C : ℝ} (hC : 0 < C) : 0 < loss C := by
  unfold loss patches
  positivity

variable {s N k : ℕ} {c : Site} {x : ↥(box N)} {β C z : ℝ}

theorem propagate (hpin : ExteriorPin C) (hC : 0 ≤ C) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (hz : 0 ≤ z) (hu : ∃ᶠ r in atTop, twoEnds hβ.1.le s r ≤ z)
    (h : Reach s N k c x.val) :
    Patch.τ (Bridge.freeGraph hβ.1.le (box N)) (block s N c) {x} ≤ (loss C * z)^k := by
  induction k generalizing c with
  | zero => rw [pow_zero]; exact Patch.le_one _ _ _
  | succ k ih =>
    rw [pow_succ']
    refine (through hs hβ.1.le h
      (fun j => block_upper hs hβ (next_normal s c j) hpin hC h.full (h.step j).full hz hu)
      (fun j => ih (h.step j))).trans_eq ?_
    rw [loss, ← mul_assoc (patches 40 ^ 2) C z]

theorem axial_upper (hpin : ExteriorPin C) (hC : 0 ≤ C) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (hz : 0 ≤ z) (hu : ∃ᶠ r in atTop, twoEnds hβ.1.le s r ≤ z) (k : ℕ) :
    axial (XY.freeState β) ((k+1)*(40*s)) ≤ (loss C * z)^k := by
  let L := (k+1)*(40*s)
  let y : Site := Pi.single 0 (L : ℤ)
  have hy : ‖y‖ = (L:ℝ) := by unfold y; rw [Pi.norm_single, Int.norm_natCast]
  have ht := Bridge.tendsto_freeResponse hβ.1.le eventually_subset_box 0 y
  rw [sub_zero] at ht
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop L] with N hN
  have hyN : y ∈ box N := Critical.mem_box_norm.mpr (hy.le.trans (Nat.cast_le.mpr hN))
  have h₀ : (0 : Site) ∈ box N := by simp [Critical.mem_box_norm]
  let x : ↥(box N) := ⟨y,hyN⟩
  have h : Reach s N k 0 x.val := by
    have he : (L : ℝ) = k * (40 * (s:ℝ)) + 40*s := by
      unfold L
      push_cast
      ring
    have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
    constructor
    · rw [norm_zero, zero_add]
      exact le_trans (by linarith only [he, hs']) (Nat.cast_le.mpr hN)
    · rw [show x.val = y from rfl, sub_zero, hy, he]
      linarith
  rw [Bridge.freeResponse, dite_eq_left (And.intro h₀ hyN)]
  have h₁ : (⟨0,h₀⟩ : ↥(box N)) ∈ block s N 0 := mem_block.mpr (centre_mem s 0)
  have h₂ := endpoint (Bridge.freeGraph hβ.1.le (box N)) h₁
    (Finset.mem_singleton_self x) h.apart
  exact h₂.trans (propagate hpin hC hβ hs hz hu h)

/-- Any recurring cap on the wired two-box reading must pay the
full axial propagation factor, with a loss independent of s and β. -/
theorem necessary (hpin : ExteriorPin C) (hC : 0 < C) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hs : 1 ≤ s) (hz : 0 < z) (hu : ∃ᶠ r in atTop, twoEnds hβ.1.le s r ≤ z) :
    Real.exp (-(40 * (s:ℝ)) * m β) ≤ loss C * z := by
  have h := rate_bound hβ (mul_pos (loss_pos hC) hz) (by omega : 1 ≤ 40*s)
    (axial_upper hpin hC.le hβ hs hz.le hu)
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
end
