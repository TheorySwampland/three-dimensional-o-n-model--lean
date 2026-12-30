module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Mirror
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common radius giving both projection and separation from the farther endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Lift

open Finset Critical Readout
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine)

local notation "moveBox" => StatisticalMechanics.move

variable {M l n s : ℕ} {z : Site}

/-- Radius in cells of the fine table. Near the pair it is one
parent width. Beyond the pair it grows with the distance. -/
def reach (M l : ℕ) (z : Site) : ℕ :=
  max (width M) ⌊‖z‖ / (64*((l:ℝ)+1))⌋₊

theorem reach_lower (M l : ℕ) (z : Site) : width M ≤ reach M l z := le_max_left _ _

theorem reach_upper (hw : width M ≤ n) (hz : z ∈ box n) (l : ℕ) : reach M l z ≤ n := by
  refine max_le hw (Nat.floor_le_of_le ?_)
  exact (div_le_self (norm_nonneg _) (by linarith only [Nat.cast_nonneg (α := ℝ) l])).trans
    (mem_box_norm.mp hz)

theorem reach_cover (M l : ℕ) (z : Site) :
    1+‖z‖ ≤ 256*((l:ℝ)+1)*reach M l z := by
  have ht : (1:ℝ) ≤ reach M l z := Nat.one_le_cast.mpr
    ((width_pos M).trans_le (reach_lower M l z))
  have h₁ : ‖z‖ / (64*((l:ℝ)+1)) < (reach M l z:ℝ)+1 :=
    (Nat.lt_floor_add_one _).trans_le (add_le_add
      (Nat.cast_le.mpr (le_max_right _ _)) le_rfl)
  have h₂ := (div_lt_iff₀ (by positivity)).mp h₁
  have h₃ := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) l)
  linarith only [h₂,h₃,ht,Nat.cast_nonneg (α := ℝ) l]

theorem reach_far (h : width M < reach M l z) :
    64*((l:ℝ)+1)*reach M l z ≤ ‖z‖ := by
  have he : reach M l z = ⌊‖z‖ / (64*((l:ℝ)+1))⌋₊ := max_eq_right
    (by unfold reach at h; omega)
  rw [he,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem reach_clear (M l : ℕ) (z : Site) :
    reach M l z ≤ width M ∨
      Disjoint (region M (box (4*l))) (moveBox z (box (reach M l z))) := by
  by_cases h : reach M l z ≤ width M
  · exact .inl h
  right
  rw [region_box]
  have hw : (width M:ℝ) < reach M l z := Nat.cast_lt.mpr (lt_of_not_ge h)
  have hm : (M:ℝ) ≤ width M := Nat.cast_le.mpr (by unfold width; omega)
  have hh : ((combine (4*l) M:ℕ):ℝ) + reach M l z < ‖z‖ := by
    unfold combine
    push_cast
    linarith only [reach_far (lt_of_not_ge h),hw,hm,
      mul_le_mul_of_nonneg_left hw.le (Nat.cast_nonneg (α := ℝ) l),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) (width M)),
      Nat.cast_nonneg (α := ℝ) M]
  have hd := separate (x := 0) (y := z) (r := combine (4*l) M) (s := reach M l z)
    (by rw [dist_zero_left]; exact hh)
  rwa [Wall.zero_box] at hd

/-- There is an endpoint whose old wall remains disjoint from
the new wall of the fine alarm. -/
theorem far_end (M : ℕ) (hl : 64*(s+1) ≤ l) (z : Site) :
    ∃ x : Site, (x = 0 ∨ x = pole l) ∧
      4*((reach M l z:ℝ) + (width M:ℝ)*s) < dist z (width M • x) := by
  have hl' : 64*((s:ℝ)+1) ≤ l := by exact_mod_cast hl
  have hw : 0 < (width M:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have hh := mul_le_mul_of_nonneg_left hl' hw.le
  rcases le_or_gt (reach M l z) (width M) with h|h
  · have hd := dist_triangle_left (0:Site) (width M • pole l) z
    rw [dist_zero_left,norm_site_smul (width_pos M),pole_norm] at hd
    by_cases he : 4*((reach M l z:ℝ)+(width M:ℝ)*s) < dist z 0
    · exact ⟨0,.inl rfl,by rw [smul_zero]; exact he⟩
    refine ⟨pole l,.inr rfl,?_⟩
    linarith only [(Nat.cast_le.mpr h : (reach M l z:ℝ) ≤ width M),hh,hd,le_of_not_gt he,hw,
      mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) s)]
  refine ⟨0,.inl rfl,?_⟩
  rw [smul_zero,dist_zero_right]
  have he : (width M:ℝ) ≤ reach M l z := Nat.cast_le.mpr h.le
  linarith only [reach_far h,hh,hw,he,
    mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) l),
    mul_nonneg hw.le (Nat.cast_nonneg (α := ℝ) s)]

end Lift

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
