module

public import ONModel3D.StatisticalMechanics.Directional.Neighbor
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Pressure
import ONModel3D.StatisticalMechanics.Stiffness.Geometry.Rim
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Spreading paths from a site. The path goes along one axis, turns at a
uniform distance between n and 2 n, and spreads over a square by two transverse
legs. If a function drops along each step up to a cost of the starting point,
then its value is paid by the costs with small weights off the first line and
by the average over the final cube, continuity/stem.md section 3 and
continuity/span.md section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open PhaseDiagram
open Directional (adjacent mem_adjacent)

/-- The point with given coordinates in the frame of an axis and a sign. -/
def spot (z : Site) (k : Fin 3) (s a b c : ℤ) : Site :=
  z + Pi.single k (s * a) + Pi.single (k + 1) b + Pi.single (k + 2) c

section Point

variable {z y : Site} {k : Fin 3} {s a b c a' b' c' : ℤ}

theorem spot_zero (z : Site) (k : Fin 3) (s : ℤ) : spot z k s 0 0 0 = z := by simp [spot]

theorem spot_axis (z : Site) (k : Fin 3) (s a b c : ℤ) : spot z k s a b c k = z k + s * a := by
  fin_cases k <;> simp [spot]

theorem spot_left (z : Site) (k : Fin 3) (s a b c : ℤ) :
    spot z k s a b c (k + 1) = z (k + 1) + b := by
  fin_cases k <;> simp [spot]

theorem spot_right (z : Site) (k : Fin 3) (s a b c : ℤ) :
    spot z k s a b c (k + 2) = z (k + 2) + c := by
  fin_cases k <;> simp [spot]

theorem spot_inj (hs : s = 1 ∨ s = -1) (h : spot z k s a b c = spot z k s a' b' c') :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 := congrFun h k
  have h2 := congrFun h (k + 1)
  have h3 := congrFun h (k + 2)
  rw [spot_axis, spot_axis] at h1
  rw [spot_left, spot_left] at h2
  rw [spot_right, spot_right] at h3
  refine ⟨?_, by omega, by omega⟩
  rcases hs with rfl | rfl <;> omega

theorem axis_cases (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  fin_cases k <;> fin_cases i <;> decide

theorem spot_mem {M : ℕ} (hs : s = 1 ∨ s = -1) (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    spot z k s a b c ∈ move z (box M) := by
  refine Geometry.mem_move_box.mpr fun i => ?_
  rcases axis_cases k i with rfl | rfl | rfl
  · rw [spot_axis, add_sub_cancel_left, abs_mul]
    rcases hs with rfl | rfl <;> simpa using ha
  · rwa [spot_left, add_sub_cancel_left]
  · rwa [spot_right, add_sub_cancel_left]

theorem step_axis (hs : s = 1 ∨ s = -1) (z : Site) (k : Fin 3) (a b c : ℤ) :
    spot z k s (a + 1) b c ∈ adjacent (spot z k s a b c) := by
  refine mem_adjacent.mpr ⟨k, ?_⟩
  have h : (Pi.single k (s * (a + 1)) : Site) = Pi.single k (s * a) + Pi.single k s := by
    rw [← Pi.single_add, mul_add, mul_one]
  rcases hs with rfl | rfl
  · left
    rw [spot, h, spot]
    abel
  · right
    rw [spot, h, spot, Pi.single_neg]
    abel

theorem step_left (z : Site) (k : Fin 3) (s a b c : ℤ) :
    spot z k s a (b + 1) c ∈ adjacent (spot z k s a b c) :=
  mem_adjacent.mpr ⟨k + 1, .inl (by rw [spot, spot, Pi.single_add]; abel)⟩

theorem step_right (z : Site) (k : Fin 3) (s a b c : ℤ) :
    spot z k s a b (c + 1) ∈ adjacent (spot z k s a b c) :=
  mem_adjacent.mpr ⟨k + 2, .inl (by rw [spot, spot, Pi.single_add]; abel)⟩

end Point

/-- A function which drops along each step up to a cost of the starting point. -/
structure Drops (f w : Site → ℝ) (B : ℝ) : Prop where
  bond : 0 ≤ B
  cost : ∀ x, 0 ≤ w x
  step : ∀ x, ∀ y ∈ adjacent x, f x ≤ B + w x + f y

variable {f w : Site → ℝ} {B : ℝ}

/-- The value at the start of a path. -/
theorem Drops.walk (h : Drops f w B) (γ : ℕ → Site) (hγ : ∀ i, γ (i + 1) ∈ adjacent (γ i)) (n : ℕ) :
    f (γ 0) ≤ n * B + ∑ i ∈ Finset.range n, w (γ i) + f (γ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h.step _ _ (hγ n)
    rw [Finset.sum_range_succ]
    push_cast
    linarith only [ih, h1]

/-- The value at a site against a corner in the transverse plane, inside a box. -/
theorem Drops.corner (h : Drops f w B) (u : Site) {q : ℕ} {i j : ℕ} (hi : i < q) (hj : j < q) :
    f u ≤ 2 * q * B + ∑ x ∈ move u (box q), w x + f (spot u 0 1 0 i j) := by
  have hs : (1:ℤ) = 1 ∨ (1:ℤ) = -1 := .inl rfl
  have h1 := h.walk (fun m : ℕ => spot u 0 1 0 (m:ℤ) 0) (fun m => by
    push_cast; exact step_left u 0 1 0 m 0) i
  have h2 := h.walk (fun m : ℕ => spot u 0 1 0 (i:ℤ) (m:ℤ)) (fun m => by
    push_cast; exact step_right u 0 1 0 i m) j
  simp only [Nat.cast_zero, spot_zero] at h1 h2
  let e1 : ℕ → Site := fun m => spot u 0 1 0 (m:ℤ) 0
  let e2 : ℕ → Site := fun m => spot u 0 1 0 (i:ℤ) (m:ℤ)
  have i1 : Set.InjOn e1 (Finset.range i) := fun a _ b _ hab => by
    exact_mod_cast (spot_inj hs hab).2.1
  have i2 : Set.InjOn e2 (Finset.range j) := fun a _ b _ hab => by
    exact_mod_cast (spot_inj hs hab).2.2
  have hd : Disjoint ((Finset.range i).image e1) ((Finset.range j).image e2) := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx'
    have h3 := (spot_inj hs hab).2.1
    have := Finset.mem_range.mp ha
    omega
  have h3 : ∑ m ∈ Finset.range i, w (e1 m) + ∑ m ∈ Finset.range j, w (e2 m) ≤
      ∑ x ∈ move u (box q), w x := by
    rw [← Finset.sum_image i1, ← Finset.sum_image i2, ← Finset.sum_union hd]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h.cost x
    rcases Finset.mem_union.mp hx with hx | hx <;> obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx <;>
      have := Finset.mem_range.mp ha <;> refine spot_mem hs ?_ ?_ ?_ <;>
        first | (rw [abs_zero]; omega) | (rw [Nat.abs_cast]; omega)
  have h4 : (i:ℝ) * B ≤ q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi.le) h.bond
  have h5 : (j:ℝ) * B ≤ q * B := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) h.bond
  simp only [e1, e2] at h3
  linarith only [h1, h2, h3, h4, h5]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
