module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Axial.Jump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact quadrature for the logarithmic jumps assigns
half of each jump to each neighboring cell. On either cell the
reciprocal length differs from the site number by at most one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial

open NonGaussian Real MeasureTheory Set
open Threshold (axial)
open Window.Ramp.Budget.Plan.Scale (State)

variable {ν : State} {n m : ℕ} {t v D H : ℝ} {j : ℝ → ℝ}

def cell (t : ℝ) (m : ℕ) := Ico (edge t m) (edge t (m-1))
def length (t : ℝ) (m : ℕ) := edge t (m-1) - edge t m

def mass (ν : State) (j : ℝ → ℝ) (t : ℝ) (n m : ℕ) :=
  (cell t m).indicator (fun _ => j (edge t n) * drop ν n / length t m)

theorem mem_cell (hm : 2 ≤ m) : v ∈ cell t m ↔ width (t-v) = m := by
  rw [cell,mem_Ico,edge_le (by omega : 0 < m),← not_le,
    edge_le (by omega : 0 < m-1)]
  omega

theorem length_bounds (hm : 2 ≤ m) (t : ℝ) :
    1 / (m:ℝ) ≤ length t m ∧ length t m ≤ 1 / ((m:ℝ)-1) := by
  have hl : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hh := log_bracket (Nat.cast_pos.mpr (by omega : 0 < m) : (0:ℝ) < m) hl
  rw [sub_sub_cancel] at hh
  rw [length,edge,edge,Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one,sub_sub_sub_cancel_left]
  exact hh

theorem length_pos (hm : 2 ≤ m) (t : ℝ) : 0 < length t m :=
  (one_div_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < m))).trans_le (length_bounds hm t).1

theorem length_le (hm : 2 ≤ m) (t : ℝ) : length t m ≤ 1 :=
  (length_bounds hm t).2.trans (div_le_self zero_le_one (by
    have h : (2:ℝ) ≤ m := by exact_mod_cast hm
    linarith only [h]))

theorem density_error (hm : 2 ≤ m) (t : ℝ) :
    |(length t m)⁻¹ - m| ≤ 1 := by
  have hh := length_bounds hm t
  have hp := length_pos hm t
  have hl : 0 < (m:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < m))
  have hb := (div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < m) : (0:ℝ) < m)).mp hh.1
  have ha := (le_div_iff₀ hl).mp hh.2
  rw [← one_div]
  exact abs_le.mpr ⟨le_sub_iff_add_le.mpr (by
    rw [le_div_iff₀ hp]
    linarith only [ha]),sub_le_iff_le_add.mpr (by
    rw [div_le_iff₀ hp]
    linarith only [hb,hp])⟩

theorem distance (hv : v ∈ cell t m) (he : m = n ∨ m = n+1) :
    |edge t n - v| ≤ length t m := by
  obtain ⟨ha,hb⟩ := hv
  unfold length
  rcases he with rfl | rfl
  · exact abs_le.mpr ⟨by linarith only [ha,hb],by linarith only [ha,hb]⟩
  simp only [Nat.add_sub_cancel] at hb ⊢
  exact abs_le.mpr ⟨by linarith only [ha,hb],by linarith only [ha,hb]⟩

theorem mass_integrable (ν : State) (j : ℝ → ℝ) (t : ℝ) (n m : ℕ) :
    Integrable (mass ν j t n m) := by
  rw [mass,cell,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const measure_Ico_lt_top.ne

theorem integral_mass (ν : State) (j : ℝ → ℝ) (t : ℝ) (n : ℕ) (hm : 2 ≤ m) :
    ∫ v, mass ν j t n m v = j (edge t n) * drop ν n := by
  have hp := length_pos hm t
  rw [mass,cell,integral_indicator measurableSet_Ico,setIntegral_const,
    Real.volume_real_Ico,max_eq_left (show 0 ≤ edge t (m-1) - edge t m from hp.le),smul_eq_mul]
  change length t m * (_ / length t m) = _
  field_simp

theorem mass_off (hs : ∀ v, 1 < |v| → j v = 0) (hv : 2 < |v|)
    (hm : 2 ≤ m) (he : m = n ∨ m = n+1) : mass ν j t n m v = 0 := by
  by_cases h : v ∈ cell t m
  · have hd := (distance h he).trans (length_le hm t)
    have hh : 1 < |edge t n| := by
      have hb := abs_sub_abs_le_abs_sub v (edge t n)
      rw [abs_sub_comm v] at hb
      linarith only [hv,hd,hb]
    rw [mass,indicator_of_mem h,hs _ hh,zero_mul,zero_div]
  exact indicator_of_notMem h _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Axial
end
