module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion.Shell

/-! Produce a uniform positive test price from a lower bound on
the axial two-point function. All clock limits are taken after
choosing the periodic volume and the actual target window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion

open Filter NonGaussian StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open Scaling.Thermal.Length
open Region (place)
open Weak (level)
open Critical (pointDecayConstant pointDecayConstant_pos mem_box_norm)
open Bridge (response)

variable {P : Side} {l s i : ℕ} {y : Site} {d c B : ℝ}

/-- The large period guarantees the shell is represented in one
coordinate chart. No condition on the rest of the word is needed. -/
theorem shell_witness (hl : 4 ≤ l) (hs : 1 ≤ s) (hd : 0 < d)
    (hB : 0 < B) (hB' : B ≤ d / (4 * ((l:ℝ)+5)^3 * (2 * pointDecayConstant)^2))
    (hp : 2*(2*(l*s+4*s)) < P.val) (o : Cube P)
    (hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ))
    (hr : d * level betaChi s ^ 2 / 2 ≤ response (Region.graph P) 1 (place o y) o)
    (hf : ∀ u : Cube P, Jump.full (Region.graph P) 1 (place u) betaChi (2*(l*s+4*s))) :
    Region.Witness P l s B := by
  let u := level betaChi s ^ 2
  let L := ((l:ℝ)+5)^3
  let C := 2 * pointDecayConstant
  have hu : 0 < u := pow_pos (Weak.level_pos (in_band critical.property) hs) _
  have hL : 0 < L := by unfold L; positivity
  have hC : 0 < C := mul_pos two_pos pointDecayConstant_pos
  have hh : L * (d/(4*L) * u) < response (Region.graph P) 1 (place o y) o := by
    refine lt_of_lt_of_le ?_ hr
    change L * (d/(4*L) * u) < d*u/2
    rw [← mul_assoc,show L * (d/(4*L)) = d/4 by field_simp]
    linarith only [mul_pos hd hu]
  obtain ⟨z,hz,hv⟩ := window hs hy hp o (show 0 ≤ d/(4*L) * u by positivity) hh
  obtain ⟨hz₀,hz₁,hz₂⟩ := Finset.mem_filter.mp hz
  let T := 2*(l*s+4*s)
  have hT : s ≤ T := by unfold T; omega
  have hz' : 0-z ∈ box (3*T) := by
    rw [mem_box_norm,zero_sub,norm_neg]
    exact (mem_box_norm.mp hz₀).trans (Nat.cast_le.mpr (by unfold T; omega))
  have hy' : y-z ∈ box (3*T) := by
    refine mem_box_norm.mpr ((norm_sub_le y z).trans
      ((add_le_add hy.le (mem_box_norm.mp hz₀)).trans ?_))
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by unfold T; omega)
  have he (x : Site) : place (place o z) (x-z) = place o x := by
    rw [← Region.place_add,sub_add_cancel]
  have h₀ : place o 0 = o := by simp [place]
  have hm : ∀ j ∈ ball (3*s) (place o z), response (Region.graph P) 1 o j ≤ C * u := by
    have h := cap hl hs hT (hf (place o z)) hz' hz₁
    rw [he,h₀] at h
    exact h
  have hm' := cap hl hs hT (hf (place o z)) hy' hz₂
  rw [he] at hm'
  have hf' := mean_cap (by omega) hm'
  have hp' : 2*(l*s+5*s+l*s) < P.val := by omega
  have ha : place o y ∉ ball (l*s) (place o z) := by
    rw [Region.shifted_ball hp' hz₀,Region.position_place hp o (mem_box_norm.mpr hy.le)]
    exact hz₂
  have hb : o ∉ ball (l*s) (place o z) := by
    rw [Region.shifted_ball hp' hz₀]
    have h := Region.position_place hp o (show (0:Site) ∈ box T by simp [mem_box_norm])
    rw [h₀] at h
    rw [h]
    exact hz₁
  refine witness hl hs ha hb (mul_pos hC hu).le hm ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf' hB.le) (mul_pos hC hu).le) ?_
  change B * (C*u) * (C*u) < _
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB' (mul_pos hC hu).le) (mul_pos hC hu).le) ?_
  change d / (4*L*C^2) * (C*u) * (C*u) < _
  rw [show d / (4*L*C^2) * (C*u) * (C*u) = d/(4*L) * u * u by field_simp]
  exact mul_lt_mul_of_pos_right hv hu

theorem supported (hl : 4 ≤ l) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ B ≤ 1 ∧ ∀ i : ℕ,
      c * level betaChi (2^i)^2 ≤ Critical.Drop.axial (XY.freeState betaChi) (2^i) →
      Supported l i B := by
  obtain ⟨d,hd,h⟩ := axial_multiple hc (2*(l+4))
  let B := min 1 (d / (4 * ((l:ℝ)+5)^3 * (2 * pointDecayConstant)^2))
  have hC := pointDecayConstant_pos
  have hB : 0 < B := lt_min one_pos (by positivity)
  refine ⟨B,hB,min_le_left ..,fun i hi => Eventually.frequently ?_⟩
  let s := (2:ℕ)^i
  let y : Site := Pi.single 0 (↑(2*(l+4)*s:ℕ) : ℤ)
  have hy : ‖y‖ = ↑(2*(l*s+4*s):ℕ) := by
    rw [show 2*(l*s+4*s) = 2*(l+4)*s by ring]
    rw [Pi.norm_single,Int.norm_eq_abs,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  filter_upwards [periodic_lower y,Region.eventual_full (2*(l*s+4*s)),
    Susceptibility.Kernel.tendsto_side.eventually
      (eventually_gt_atTop (2*(2*(l*s+4*s))))] with P hr hf hp
  exact shell_witness hl (one_le_pow₀ one_le_two) hd hB (min_le_right ..) hp 0 hy
    ((div_le_div_of_nonneg_right (h i hi) zero_le_two).trans (hr 0))
    (fun u => hf u 1 le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Completion
