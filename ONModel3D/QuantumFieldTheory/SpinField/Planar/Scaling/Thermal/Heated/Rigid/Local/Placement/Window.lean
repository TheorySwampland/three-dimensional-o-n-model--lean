module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Mark.Placement
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Arm.Aligned

/-! Two fixed fractions of the row width. The first gives three disjoint predictions
and the second will serve both as averaging radius and as a displacement. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Stress Filter

variable {x y z : Site} {K r l n : ℕ} {δ θ : ℝ}

theorem windows (hδ : 0 < δ) :
    ∃ t > (0:ℝ), ∀ θ > (0:ℝ), ∃ a > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∃ r l : ℕ, 2 ≤ l ∧ 32*l ≤ r ∧ (l:ℝ) ≤ θ*r ∧ a*n ≤ (l:ℝ) ∧
        t*n ≤ (r:ℝ) ∧ r ≤ n ∧ 16*(r:ℝ) ≤ δ*n := by
  let t := min (1/2) (δ/32)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t,ht,fun θ hθ => ?_⟩
  let a := min (t/64) (θ*t/2)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a,ha,?_⟩
  have hb : a ≤ t/64 := min_le_left ..
  have hc : a ≤ θ*t/2 := min_le_right ..
  have hd : t ≤ 1/2 := min_le_left ..
  have he : t ≤ δ/32 := min_le_right ..
  filter_upwards [((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha).eventually_ge_atTop 2]
    with n hn
  change 2 ≤ a*(n:ℝ) at hn
  let r := ⌊2*t*n⌋₊
  let l := ⌊2*a*n⌋₊
  have h₁ : (r:ℝ) ≤ 2*t*n := Nat.floor_le (by positivity)
  have h₂ : 2*t*n < (r:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (l:ℝ) ≤ 2*a*n := Nat.floor_le (by positivity)
  have h₄ : 2*a*n < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hb' := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg n)
  have hl : a*n ≤ (l:ℝ) := by linarith only [h₄,hn]
  have hr : t*n ≤ (r:ℝ) := by linarith only [h₂,hb',hn]
  refine ⟨r,l,?_,?_,?_,hl,hr,?_,?_⟩
  · exact_mod_cast hn.trans hl
  · exact_mod_cast (show 32*(l:ℝ) ≤ r by linarith only [h₃,hb',hr])
  · linarith only [h₃,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hr hθ.le]
  · exact Nat.cast_le.mp (show (r:ℝ) ≤ n by
      linarith only [h₁,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)])
  linarith only [h₁,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]

theorem inside (hx : x ∈ box (K*n)) (hy : y ∈ box (K*n)) (hz : z ∈ box (K*n))
    (hxy : δ*n ≤ ‖x-y‖) (hxz : δ*n ≤ ‖x-z‖) (hyz : δ*n ≤ ‖y-z‖)
    (hr : 1 ≤ r) (hr' : r ≤ n) (hd : 16*(r:ℝ) ≤ δ*n) :
    Inside ((K+1)*n) ((K+1)*n) (Mark.centers x y z) (fun _ => r) := by
  have hr₀ : (1:ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hg : 4*(r:ℝ)+4*(r:ℝ)+2 < δ*n := by linarith only [hr₀,hd]
  have h (i) : Mark.centers x y z i ∈ box (K*n) := by
    cases i with
    | none => exact hz
    | some b => cases b
                · exact hy
                · exact hx
  rw [add_mul,one_mul]
  refine ⟨fun i _ => ⟨hr,fun j hij => ?_⟩,
    fun i => Fixed.Shell.Arm.move_subset (h i) (by omega),
    fun i => Fixed.Shell.Arm.move_subset (h i) (by omega),
    fun i => Fixed.Shell.Arm.move_subset (h i) (by omega)⟩
  have hzx := hxz
  have hzy := hyz
  have hyx := hxy
  rw [norm_sub_rev] at hzx hzy hyx
  refine hg.trans_le ?_
  rw [dist_eq_norm]
  fin_cases i <;> fin_cases j <;> first
    | exact (hij rfl).elim
    | exact hxy
    | exact hxz
    | exact hyz
    | exact hyx
    | exact hzx
    | exact hzy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
