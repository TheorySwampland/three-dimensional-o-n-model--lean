module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Pool
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Sampling
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The horizontal pool supplies a partner at each face site.
Both coarse weights are supported on horizontal plates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open NonGaussian.Encounter (cube mem_cube)
open NonGaussian.Dipole.Label (Far)
open Critical (mem_box_norm)
open Scaling.Thermal.Length.Return (Active)
open Current.Twist.Row.Label
open Current.Twist.Row.Label.Moment (inward inward_abs inward_value inward_injective)

variable {s t k n : ℕ} {x y z o : Site} {g c A : ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem horizontal_coord (hy : y ∈ horizontal s) (i : Fin 3) :
    0 ≤ y i ∧ y i ≤ 2 * (s : ℤ) := by
  obtain ⟨h₀, h₁, h₂⟩ := mem_horizontal.mp hy
  fin_cases i
  · change 0 ≤ y 0 ∧ y 0 ≤ 2 * (s : ℤ)
    omega
  · change 0 ≤ y 1 ∧ y 1 ≤ 2 * (s : ℤ)
    omega
  · change 0 ≤ y 2 ∧ y 2 ≤ 2 * (s : ℤ)
    omega

private theorem inward_height (hy : y ∈ horizontal s) : inward z x y 0 = x 0 := by
  simp [inward, (mem_horizontal.mp hy).1]

private theorem inward_plate (ht : 2 * s ≤ 3 * t) (hx : x ∈ plate t z) (hy : y ∈ horizontal s) :
    inward z x y ∈ plate t z := by
  obtain ⟨hx', hx₀⟩ := mem_plate.mp hx
  rw [box_mem_iff] at hx'
  refine mem_plate.mpr ⟨(box_mem_iff _ _).mpr ?_, (inward_height hy).trans hx₀⟩
  intro i
  have hi := hx' i
  have hy' := horizontal_coord hy i
  have ht' : (2 : ℤ) * s ≤ 3 * (t : ℤ) := by exact_mod_cast ht
  simp only [Pi.sub_apply, inward] at hi ⊢
  split <;> push_cast at hi ⊢ <;> omega

private theorem inward_distance (hy : y ∈ horizontal s) (x z : Site) :
    Far s (inward z x y) x ∧ dist (inward z x y) x ≤ ((2 * s : ℕ) : ℝ) := by
  rw [Far, dist_comm (inward z x y) x, dist_eq_norm]
  constructor
  · refine le_trans ?_ (norm_le_pi_norm _ 1)
    rw [Int.norm_eq_abs, ← Int.cast_abs, inward_abs]
    exact_mod_cast (mem_horizontal.mp hy).2.1.1.trans (le_abs_self _)
  rw [← mem_box_norm, box_mem_iff]
  intro i
  have hi := horizontal_coord hy i
  have h : |(x - inward z x y) i| ≤ ((2 * s : ℕ) : ℤ) := by
    rw [inward_abs, abs_of_nonneg hi.1]
    exact_mod_cast hi.2
  exact abs_le.mp h

theorem Pool.partner (p : Pool ν s k g) (hν : Active ν) (ht : 2 * s ≤ 3 * t)
    (hx : x ∈ plate t z) (hy : y ∈ p.points) : Moment.Partner ν (plate t z) s g x (inward z x y) := by
  have hh := p.inside hy
  have hd := inward_distance hh x z
  refine ⟨inward_plate ht hx hh, hd.1, hd.2, ?_, ?_⟩
  · rw [inward_value hν]
    exact (p.price _ hy).1
  rw [inward_value hν]
  exact (p.price _ hy).2

private theorem cube_plate (hx : x ∈ cube o n) (ht : x ∈ plate t z) :
    x ∈ plate n (Function.update o 0 (z 0)) := by
  have hz := (mem_plate.mp ht).2
  rw [mem_plate, box_mem_iff]
  refine ⟨fun i => ?_, by simpa using hz⟩
  have hi := mem_cube.mp hx i
  simp only [Pi.sub_apply]
  by_cases h : i = 0
  · subst i
    rw [Function.update_self, hz, sub_self]
    omega
  rw [Function.update_of_ne h]
  push_cast
  omega

private theorem moved_plate (hn : 2 * s ≤ 3 * n) (hx : x ∈ plate n o)
    (hy : y ∈ horizontal s) : inward z x y ∈ plate (2 * n) o := by
  obtain ⟨hx', h₀⟩ := mem_plate.mp hx
  have hd := (inward_distance hy x z).2
  rw [dist_eq_norm, ← mem_box_norm, box_mem_iff] at hd
  rw [box_mem_iff] at hx'
  refine mem_plate.mpr ⟨(box_mem_iff _ _).mpr ?_, (inward_height hy).trans h₀⟩
  intro i
  have h₁ := hx' i
  have h₂ := hd i
  have hn' : (2 : ℤ) * s ≤ 3 * (n : ℤ) := by exact_mod_cast hn
  simp only [Pi.sub_apply] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  omega

theorem Pool.sampling (p : Pool ν s k g) (hν : Active ν) (ht : 2 * s ≤ 3 * t)
    {M : ℕ} (hn : n = M * s) (hs : 1 ≤ s) (hM : 1200 ≤ M)
    (hc : ((n : ℝ)^2)⁻¹ ≤ c) (ha : 8 * (k + 1 : ℝ) * (M : ℝ)^3 * (n : ℝ)^2 ≤ A)
    (o z : Site) : Nonempty (Moment.Sampling ν (plate t z) (cube o n) s g c A) := by
  let w : Site := Function.update o 0 (z 0)
  let B := plate n w
  let V := plate (2 * n) w
  let T (x : Site) := p.points.image (inward z x)
  have hM' : 1 ≤ M := by omega
  have hn₀ : 1 ≤ n := by rw [hn]; exact Nat.mul_pos hM' hs
  have hns : 2 * s ≤ 3 * n := by
    have hsn : s ≤ n := by rw [hn]; exact Nat.le_mul_of_pos_left s hM'
    omega
  have hp : p.points.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left ((pow_pos hs 2).trans_le p.size))
  have hB := plate_size hn₀ w
  have hV := plate_size (show 1 ≤ 2 * n by omega) w
  have hVl : (n : ℝ)^2 ≤ (V.card : ℝ) :=
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (show n ≤ 2 * n by omega)) 2).trans hV.1
  have hBc : (B.card : ℝ)⁻¹ ≤ c := by
    refine le_trans ?_ hc
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hB.1
  have hVc : (V.card : ℝ)⁻¹ ≤ c := by
    refine le_trans ?_ hc
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) hVl
  have hA₀ : 0 ≤ A := (show 0 ≤ 8 * (k + 1 : ℝ) * (M : ℝ)^3 * (n : ℝ)^2 by positivity).trans ha
  have hVu : (V.card : ℝ) ≤ 169 * (n : ℝ)^2 := by
    change ((plate (2 * n) w).card : ℝ) ≤ _
    rw [plate_card, Nat.cast_pow]
    have hu : (↑(6 * (2 * n) + 1 : ℕ) : ℝ) ≤ 13 * (n : ℝ) := by
      exact_mod_cast (show 6 * (2 * n) + 1 ≤ 13 * n by omega)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2).trans_eq (by ring)
  have hsize : (s : ℝ)^2 ≤ (k + 1 : ℝ) * p.points.card := by exact_mod_cast p.size
  have hprice : (B.card : ℝ) * V.card ≤ A * p.points.card := by
    calc
      _ ≤ (49 * (n : ℝ)^2) * (169 * (n : ℝ)^2) :=
        mul_le_mul hB.2 hVu (Nat.cast_nonneg _) (by positivity)
      _ = 8281 * (n : ℝ)^4 := by ring
      _ ≤ 8 * (M : ℝ) * (n : ℝ)^4 := by
        have hM₀ : (1200 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        exact mul_le_mul_of_nonneg_right (by linarith only [hM₀]) (by positivity)
      _ = 8 * (M : ℝ)^3 * (n : ℝ)^2 * (s : ℝ)^2 := by rw [hn]; push_cast; ring
      _ ≤ 8 * (M : ℝ)^3 * (n : ℝ)^2 * ((k + 1 : ℝ) * p.points.card) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = (8 * (k + 1 : ℝ) * (M : ℝ)^3 * (n : ℝ)^2) * p.points.card := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
  let S := Moment.Sampling.of_sets (ν := ν) (s := s) (g := g) (plate t z) B V T
    (plate_nonempty n w) (plate_nonempty (2 * n) w) hBc hVc hA₀
    (fun x _ _ => hp.image (inward z x))
    (fun x hx hd y hy => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact ⟨moved_plate hns hx (p.inside hv), p.partner hν ht hd hv⟩)
    (fun x _ _ => by
      change (B.card : ℝ) * V.card ≤ A * (p.points.image (inward z x)).card
      rw [card_image_of_injective _ (inward_injective z x)]
      exact hprice)
  refine ⟨⟨S.first, S.second, S.weight, ?_, ?_, ?_, ?_, S.input, S.output⟩⟩
  · exact fun x hx hd y => S.nonneg x (cube_plate hx hd) hd y
  · exact fun x hx => S.sum x (cube_plate hx x.property)
  · exact fun x hx y => S.price x (cube_plate hx x.property) y
  · exact fun x hx y hq => S.support x (cube_plate hx x.property) y hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
