module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Distance
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Geometric estimates on translated cubes. Leave room for the
auxiliary sites before choosing the dyadic separation of scales. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split

open Filter StatisticalMechanics PhaseDiagram
open NonGaussian.Dipole.Label (Far)

variable {a δ : ℝ} {u w z : Site} {r : ℕ}

theorem mem {w z : Site} {r : ℕ} : w ∈ move z (box r) ↔ ‖w-z‖ ≤ (r:ℝ) := by
  rw [← Critical.mem_box_norm, ← mem_move z (w-z), add_sub_cancel]

theorem enlarged {R : ℕ} (hu : u ∈ move z (box R)) (hw : w ∈ move u (box r)) :
    w ∈ move z (box (R+r)) := by
  rw [mem, Nat.cast_add, add_comm, ← dist_eq_norm]
  exact (dist_triangle w u z).trans (by
    rw [dist_eq_norm,dist_eq_norm]
    exact add_le_add (mem.mp hw) (mem.mp hu))

theorem volume (M : ℕ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ (z : Site) (i : ℕ), ((move z (box (M * 2^i))).card:ℝ) <
      N * (δ * (↑(2^i:ℕ):ℝ)^3) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (((2:ℝ)*M+1)^3 / δ)
  refine ⟨N,fun z i => ?_⟩
  rw [move,Finset.card_map,← mul_assoc]
  exact (Stiffness.Compact.box_card_le M (one_le_pow₀ one_le_two)).trans_lt
    (mul_lt_mul_of_pos_right ((div_lt_iff₀ hδ).mp hN) (by positivity))

theorem annulus (M : ℕ) (A : ℝ) (ha : 0 < a) :
    ∃ p L : ℕ, ∀ (i j : ℕ), i + p ≤ j → ∀ (x z : Site),
      ‖x-z‖ ∈ Set.Icc (a*2^j) (A*2^j) → ∀ w ∈ move z (box (M*2^i)),
      Far (4*2^(j-p)) x w ∧ x-w ∈ box (L*2^j) := by
  obtain ⟨L,hL⟩ := exists_nat_gt (A+1)
  have hc : 0 < min 1 a := by positivity
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop (((M:ℝ)+4) / min 1 a)).exists
  refine ⟨p,L,fun i j hij x z hx w hw => ?_⟩
  have hs := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hp)
    (show 0 ≤ (2:ℝ)^(j-p) by positivity)
  rw [mul_comm ((2:ℝ)^p),mul_assoc (min 1 a),← pow_add,Nat.add_sub_of_le (by omega : p ≤ j)] at hs
  have hd : dist w z ≤ (M:ℝ) * 2^(j-p) := by
    rw [dist_eq_norm]
    have hw' := mem.mp hw
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_two] at hw'
    exact hw'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one_le_two (by omega))
      (Nat.cast_nonneg _))
  rw [← dist_eq_norm] at hx
  have ht := show 0 ≤ (2:ℝ)^j by positivity
  constructor
  · rw [Far,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_two]
    have h := hs.trans (mul_le_mul_of_nonneg_right (min_le_right ..) ht)
    linarith only [h,hd,hx.1,dist_triangle x w z]
  · rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,← dist_eq_norm]
    have h := hs.trans (mul_le_mul_of_nonneg_right (min_le_left ..) ht)
    have h' := dist_triangle x z w
    rw [dist_comm z w] at h'
    linarith only [h,hd,hx.2,h',show 0 ≤ (2:ℝ)^(j-p) by positivity,
      mul_le_mul_of_nonneg_right hL.le ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split
