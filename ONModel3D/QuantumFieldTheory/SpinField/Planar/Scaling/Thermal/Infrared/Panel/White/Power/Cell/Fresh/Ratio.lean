module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Fresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Index
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The minimum radius charges either the current child scale or one
other selected center, in physical coordinates or small-cell units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid

open Finset StatisticalMechanics
open Equator.Window
open Equator.Window.Ramp.Budget.Geometry
open Equator.Window.Ramp.Budget.Plan.Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid ν R N) {i : ℕ}
    {S : Finset (Site × ℕ)} {p : Site × ℕ}

theorem freshRadius_ratio (hi : t.σ ≤ t.height i) (hp : 1 ≤ t.freshRadius i S p) :
    (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤ 2*N^t.σ ∨
    ∃ q ∈ S.erase p, 0 < dist p.1 q.1 ∧
      (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤
        16 * ((t.r:ℝ)*N^(t.height i)) / dist p.1 q.1 := by
  have hs : 0 < (t.freshRadius i S p : ℝ) := Nat.cast_pos.mpr hp
  have hu := (radius_bound t.resolution.inner t.size.one (t.height_nonneg i)).2
  rcases t.freshRadius_cases i S p with hb | ⟨q,hq,hq'⟩
  · left
    apply (div_le_iff₀ hs).mpr
    have hl := (radius_bound t.resolution.inner t.size.one (sub_nonneg.mpr hi)).1.le
    calc
      _ ≤ (t.r:ℝ)*N^(t.height i) := hu
      _ = (t.r:ℝ)*(N^(t.height i-t.σ)*N^t.σ) := by
        rw [← Real.rpow_add t.size.base, sub_add_cancel]
      _ = (2*N^t.σ)*((t.r:ℝ)*N^(t.height i-t.σ)/2) := by ring
      _ ≤ _ := by
        rw [hb]
        exact mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num)
          (Real.rpow_nonneg t.size.base.le _))
  · have hnat : Prediction.gap p.1 q.1 ≤ 16 * t.freshRadius i S p := by omega
    have hpos : 0 < Prediction.gap p.1 q.1 := by omega
    have hd : 0 < dist p.1 q.1 := by
      rw [dist_comm, ← Prediction.gap_cast]
      exact Nat.cast_pos.mpr hpos
    have hbound : dist p.1 q.1 ≤ 16 * (t.freshRadius i S p : ℝ) := by
      rw [dist_comm, ← Prediction.gap_cast]
      exact_mod_cast hnat
    refine .inr ⟨q,hq,hd, (div_le_div_of_nonneg_right hu hs.le).trans ?_⟩
    apply (div_le_div_iff₀ hs hd).mpr
    exact (mul_le_mul_of_nonneg_left hbound (mul_nonneg (Nat.cast_nonneg _)
      (Real.rpow_nonneg t.size.base.le _))).trans_eq (by ring)

theorem freshRadius_index_ratio (hi : t.σ ≤ t.height i) {z : ℝ} (hz : t.height i ≤ z)
    (hp : 1 ≤ t.freshRadius i S p) (hpS : p ∈ S)
    (X : Site × ℕ → Site) (hX : ∀ q ∈ S, q.1 = corner t.r (X q)) :
    (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤ 2*N^t.σ ∨
    ∃ q ∈ S.erase p, (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤
      32 * N^z / (1 + (Prediction.gap (X p) (X q) : ℝ)) := by
  rcases t.freshRadius_ratio hi hp with hb | ⟨q,hq,hd,he⟩
  · exact .inl hb
  have hr : 0 < (t.r:ℝ) := Nat.cast_pos.mpr t.size.positive
  have hgap : dist p.1 q.1 = (t.r:ℝ) * (Prediction.gap (X p) (X q) : ℝ) := by
    rw [hX p hpS, hX q (mem_erase.mp hq).2, corner_distance t.size.positive,
      Prediction.gap_cast, dist_comm (X q)]
  rw [hgap] at hd he
  have hpos : 0 < (Prediction.gap (X p) (X q) : ℝ) := pos_of_mul_pos_right hd hr.le
  have hOne : (1:ℝ) ≤ (Prediction.gap (X p) (X q) : ℝ) :=
    Nat.one_le_cast.mpr (Nat.cast_pos.mp hpos)
  refine .inr ⟨q,hq,he.trans ?_⟩
  rw [mul_left_comm 16, mul_div_mul_left _ _ hr.ne']
  refine ((div_le_div_iff₀ hpos (by positivity)).mpr ?_).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le t.size.one hz) (by norm_num)) (by positivity))
  calc
    _ ≤ (16 * N^(t.height i)) * (2 * (Prediction.gap (X p) (X q) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hOne])
        (mul_nonneg (by norm_num) (Real.rpow_nonneg t.size.base.le _))
    _ = _ := by ring

theorem freshRadius_selected_index_ratio {U : Finset Site} (ω : t.Ω U) (hi : 0 < i)
    {z : ℝ} (hz : t.height i ≤ z) (hp : 1 ≤ t.freshRadius i S p) (hpS : p ∈ S)
    (hselected : ∀ q ∈ S, ∃ b ∈ t.selected ω, location t.r ω b = q.1) :
    (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤ 2*N^t.σ ∨
    ∃ q ∈ S.erase p, (radius t.r N (t.height i) : ℝ) / t.freshRadius i S p ≤
      32 * N^z / (1 + (Prediction.gap (cell t.r p.1) (cell t.r q.1) : ℝ)) := by
  have hs := t.height_mono (Nat.succ_le_iff.mpr hi)
  rw [t.height_succ, t.height_zero, zero_add] at hs
  have hσ : t.σ ≤ t.height i := by
    unfold σ
    linarith only [hs, t.resolution.narrow, t.resolution.reserve]
  refine t.freshRadius_index_ratio hσ hz hp hpS (fun q => cell t.r q.1) fun q hq => ?_
  obtain ⟨b,_,he⟩ := hselected q hq
  rw [← he, location_cell t.size.positive]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Grid
end
