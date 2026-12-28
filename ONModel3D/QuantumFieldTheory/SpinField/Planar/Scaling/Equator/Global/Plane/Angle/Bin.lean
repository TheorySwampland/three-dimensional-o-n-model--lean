module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Definition
public import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Change one prescribed binary digit of the angular coordinate by
an exact translation. Using the half-open interval avoids exceptions at
angles with terminating expansions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Angle

open Filter MeasureTheory Set Real
open scoped Topology
open StatisticalMechanics PhaseDiagram

def bin (k : ℕ) (x : ℝ) := ⌊(2:ℝ)^k*x⌋₊

def step (k : ℕ) := 1/(2:ℝ)^(k+1)

def bit (k : ℕ) (x : ℝ) : Bool := decide (bin (k+1) x % 2 = 1)

variable {x y : ℝ} {k j : ℕ}

theorem step_pos (k : ℕ) : 0 < step k := by unfold step; positivity

theorem parent (k : ℕ) (x : ℝ) : bin (k+1) x / 2 = bin k x := by
  rw [bin,bin,← Nat.floor_div_ofNat,show (2:ℝ)^(k+1)*x/2 = 2^k*x by rw [pow_succ]; ring]

theorem earlier (h : bin k x = bin k y) (hj : j ≤ k) : bin j x = bin j y := by
  induction k, hj using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    apply ih
    rw [← parent n,← parent n,h]

theorem at_step (hx : 0 ≤ x) (k : ℕ) :
    bin (k+1) (x+step k) = bin (k+1) x + 1 := by
  rw [bin,bin,mul_add,step,mul_div_cancel₀ _ (by positivity),Nat.floor_add_one (by positivity)]

theorem later (hx : 0 ≤ x) (hj : k < j) : bit j (x+step k) = bit j x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le (show k+1 ≤ j from hj)
  have he : (2:ℝ)^(k+1+n+1)*step k = ↑(2^n*2:ℕ) := by
    push_cast
    rw [pow_succ,pow_add,step]
    field_simp
  rw [bit,bit,bin,bin,mul_add,he,Nat.floor_add_natCast (by positivity)]
  simp only [Nat.add_mul_mod_self_right]

theorem exchange (hx : 0 ≤ x) (h : bit k x = false) :
    bit k (x+step k) = true ∧ ∀ j ≠ k, bit j (x+step k) = bit j x := by
  have he : bin (k+1) x % 2 ≠ 1 := by simpa only [bit,decide_eq_false_iff_not] using h
  refine ⟨?_,?_⟩
  · rw [bit,at_step hx,decide_eq_true_eq]
    omega
  intro j hj
  rcases lt_or_gt_of_ne hj with hl|hl
  · have ha : bin k (x+step k) = bin k x := by
      rw [← parent,← parent k x,at_step hx]
      omega
    rw [bit,bit,earlier ha (show j+1 ≤ k from hl)]
  exact later hx hl

theorem above (hx : x ∈ Ico (0:ℝ) 1) (h : bit k x = false) :
    x+step k ∈ Ico (0:ℝ) 1 := by
  have he : bin (k+1) x % 2 ≠ 1 := by simpa only [bit,decide_eq_false_iff_not] using h
  have hu : bin (k+1) x < 2^(k+1) := by
    rw [bin,Nat.floor_lt (mul_nonneg (by positivity) hx.1),Nat.cast_pow,Nat.cast_ofNat]
    exact mul_lt_of_lt_one_right (by positivity) hx.2
  have hh : bin (k+1) (x+step k) < 2^(k+1) := by
    rw [at_step hx.1,pow_succ]
    rw [pow_succ] at hu
    omega
  have hl := add_nonneg hx.1 (step_pos k).le
  rw [bin,Nat.floor_lt (mul_nonneg (by positivity) hl),Nat.cast_pow,Nat.cast_ofNat] at hh
  exact ⟨hl,(mul_lt_mul_iff_right₀ (by positivity : 0 < (2:ℝ)^(k+1))).mp
    (by rw [mul_one]; exact hh)⟩

theorem below (hy : y ∈ Ico (0:ℝ) 1) (h : bit k y = true) :
    y-step k ∈ Ico (0:ℝ) 1 ∧ bit k (y-step k) = false := by
  have he : bin (k+1) y % 2 = 1 := by simpa only [bit,decide_eq_true_eq] using h
  have hb : 1 ≤ bin (k+1) y := by omega
  rw [bin,Nat.le_floor_iff (mul_nonneg (by positivity) hy.1),Nat.cast_one] at hb
  have hl : 0 ≤ y-step k := sub_nonneg.mpr ((div_le_iff₀' (by positivity)).mpr hb)
  refine ⟨⟨hl,(sub_le_self _ (step_pos k).le).trans_lt hy.2⟩,?_⟩
  have ha := at_step hl k
  rw [sub_add_cancel] at ha
  rw [bit,decide_eq_false_iff_not]
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Angle
end
