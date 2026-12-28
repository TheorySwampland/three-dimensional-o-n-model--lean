module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Definition
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A dyadic step for summing inverse powers of the distance in lattice balls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {x y : Site} {r t m : ℕ} {p A : ℝ} {V : Finset Site}

def near (x : Site) (t : ℕ) (V : Finset Site) := V.filter (fun y => dist x y ≤ (t:ℝ))

theorem near_mono (h : r ≤ t) (x : Site) (V : Finset Site) : near x r V ⊆ near x t V :=
  fun _ hy => mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.trans (Nat.cast_le.mpr h)⟩

theorem near_subset (x : Site) (t : ℕ) (V : Finset Site) : near x t V ⊆ move x (box (2*t)) := by
  intro y hy
  rw [in_cube,dist_comm]
  exact (mem_filter.mp hy).2.trans (Nat.cast_le.mpr (by omega))

def factor (m : ℕ) (p : ℝ) := 2^p / (1-(1/2 : ℝ)^((m:ℝ)-p))

theorem half_lt (h : p < (m:ℝ)) : (1/2 : ℝ)^((m:ℝ)-p) < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr h)

theorem factor_one (hp : 0 ≤ p) (h : p < (m:ℝ)) : 1 ≤ factor m p := by
  rw [factor, le_div_iff₀ (sub_pos.mpr (half_lt h)), one_mul]
  exact (sub_le_self _ (by positivity)).trans (Real.one_le_rpow (by norm_num) hp)

theorem factor_step (h : p < (m:ℝ)) :
    factor m p * (1/2 : ℝ)^((m:ℝ)-p) + 2^p = factor m p := by
  have he : factor m p * (1-(1/2 : ℝ)^((m:ℝ)-p)) = 2^p :=
    div_mul_cancel₀ _ (sub_pos.mpr (half_lt h)).ne'
  linarith only [he]

theorem shrink (hp : p < (m:ℝ)) (hr : 1 ≤ r) (h : 2*r ≤ t) :
    ((t:ℝ)/r)^p * (r:ℝ)^m ≤ (1/2 : ℝ)^((m:ℝ)-p) * (t:ℝ)^m := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have ht' : 0 < (t:ℝ) := by exact_mod_cast (show 0 < t by omega)
  have h₀ : (r:ℝ)/t ≤ 1/2 := by
    rw [div_le_div_iff₀ ht' (by norm_num), one_mul,mul_comm]
    exact_mod_cast h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) h₀ (sub_pos.mpr hp).le) (pow_nonneg ht'.le _))
  rw [Real.rpow_sub (by positivity),Real.rpow_natCast,div_pow,
    show (t:ℝ)/r = ((r:ℝ)/t)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity)]
  exact le_of_eq (by field_simp)

theorem compare_proximity (hr : 1 ≤ r) (h : r ≤ t) (x y : Site) :
    proximity t x y ≤ (t:ℝ)/r * proximity r x y := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  refine max_le (one_le_mul_of_one_le_of_one_le
    ((one_le_div hr').mpr (Nat.cast_le.mpr h)) (proximity_one ..)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right 1 _) (by positivity : 0 ≤ (t:ℝ)/r))
  rw [← mul_div_assoc,div_mul_cancel₀ _ hr'.ne']

theorem outer_proximity (h : y ∈ near x t V \ near x (t/2) V) : proximity t x y ≤ 2 := by
  obtain ⟨hy,h'⟩ := mem_sdiff.mp h
  have hd : (↑(t/2:ℕ) : ℝ) < dist x y :=
    lt_of_not_ge fun h => h' (mem_filter.mpr ⟨(mem_filter.mp hy).1,h⟩)
  rw [← displacement,Nat.cast_lt] at hd
  refine max_le (by norm_num) ((div_le_iff₀ (by positivity)).mpr ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2))
  rw [← displacement]
  exact_mod_cast (show t ≤ 2*rad (x-y) by omega)

theorem proximity_small (h : (t:ℝ) ≤ max 1 (dist x y)) : proximity t x y = 1 :=
  max_eq_left ((div_le_one (by positivity)).mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
