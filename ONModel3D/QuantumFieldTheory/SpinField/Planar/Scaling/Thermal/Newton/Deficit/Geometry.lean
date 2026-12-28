module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Density
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Compare the covariance of two separated subsets with the variance
of the original box at one fixed radius. The only scale-dependent input
is the value of the axial correlation at that same radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit

open Critical StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open NonGaussian.Mesh (boxVariance)
open NonGaussian.Threshold (boxDensity)

variable {r R : ℕ} {c : ℝ}

def shell (r : ℕ) := box (8 * r) \ box (4 * r)

theorem shell_card (r : ℕ) : (r : ℝ)^3 ≤ (shell r).card := by
  have hs : box (4*r) ⊆ box (8*r) := Cut.box_subset (by omega)
  rw [shell,Finset.card_sdiff_of_subset hs,Nat.cast_sub (Finset.card_le_card hs),
    Pressure.box_card,Pressure.box_card]
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) r,sq_nonneg (r:ℝ),
    pow_nonneg (Nat.cast_nonneg (α := ℝ) r) 3]

private theorem distance (hr : 27 * r ≤ R) {x y : Site} (hx : x ∈ box r)
    (hy : y ∈ shell r) : (∑ i, ((y - x) i).natAbs) ≤ R := by
  have hi (i : Fin 3) : ((y - x) i).natAbs ≤ 9 * r := by
    have ha := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx i)
    have hb := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp (Finset.mem_sdiff.mp hy).1 i)
    rw [Pi.sub_apply]
    omega
  rw [Fin.sum_univ_three]
  exact (Nat.add_le_add (Nat.add_le_add (hi 0) (hi 1)) (hi 2)).trans (by omega)

theorem shell_lower (β : Band) (hr : 27 * r ≤ R) :
    (r : ℝ)^6 * axial (XY.freeState β) R ≤ between β (box r) (shell r) := by
  have hβ := in_band β.property
  have hs := free_regular hβ
  have hb : (r : ℝ)^3 ≤ (box r).card := by
    rw [Pressure.box_card]
    push_cast
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) r]
  calc
    _ ≤ (((box r).card : ℝ) * (shell r).card) * axial (XY.freeState β) R := by
      refine mul_le_mul_of_nonneg_right ?_ (hs.axial_nonneg _)
      rw [show 6 = 3+3 by decide,pow_add]
      exact mul_le_mul hb (shell_card _) (by positivity) (by positivity)
    _ = ∑ _x ∈ box r, ∑ _y ∈ shell r, axial (XY.freeState β) R := by
      rw [Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
      have h := NonGaussian.Charge.harmonic_axis_le hβ.1.le (XY.freeState_free hβ.1.le)
        (.inl rfl) (distance hr hx hy)
      rw [NonGaussian.Charge.harmonic_one,NonGaussian.Charge.harmonic_one] at h
      exact h

theorem variance_upper (β : Band) (hR : 1 ≤ R) :
    boxVariance (XY.freeState β) R ≤
      54 * slidingConstant * (R : ℝ)^3 * X β R := by
  have hb := in_band β.property
  have hs := free_regular hb
  have hR' : 0 < (R : ℝ) := Nat.cast_pos.mpr hR
  have hX : X β (2 * R) ≤ 4 * slidingConstant * X β R := by
    have he := sliding_of_reflection hs.reflection hs.symmetric hs.nonneg hR
      (show R ≤ 2 * R by omega)
    rw [Nat.cast_mul,Nat.cast_two] at he
    field_simp at he
    rw [show (2 : ℝ) ^ 2 = 4 by norm_num] at he
    exact he
  have he := flux_pair β (box R) (box R) 1 0
  simp only [← sq,flux_second,one_pow,one_mul] at he
  have hc : ((box R).card : ℝ) ≤ 27 * (R : ℝ)^3 := by
    rw [Pressure.box_card]
    push_cast
    have hm : (1 : ℝ) ≤ R := by exact_mod_cast hR
    exact (pow_le_pow_left₀ (by positivity)
      (show 2 * (R : ℝ) + 1 ≤ 3 * R by linarith) 3).trans_eq (by ring)
  have hv : between β (box R) (box R) ≤ ((box R).card : ℝ) * X β (2 * R) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ fun x hx =>
      sum_spinTwoPoint_le hs.nonneg (fun _ hy => sub_mem_double_box hy hx)
  rw [he]
  exact (div_le_div_of_nonneg_right
    (hv.trans (mul_le_mul hc hX (positive hb _).le (by positivity))) (by norm_num :
      (0 : ℝ) ≤ 2)).trans_eq (by ring)

def fraction (c : ℝ) := c / (64 ^ 6 * (54 * slidingConstant))

theorem fraction_pos (hc : 0 < c) : 0 < fraction c := by
  have := slidingConstant_pos
  unfold fraction
  positivity

theorem fraction_le (β : Band) (hR : 64 ≤ R) (hc : 0 < c)
    (hl : c * boxDensity (XY.freeState β) R ≤ axial (XY.freeState β) R) :
    fraction c * boxVariance (XY.freeState β) R ≤
      between β (box (R/32)) (shell (R/32)) := by
  have hr : (R : ℝ) ≤ 64 * ((R/32 : ℕ) : ℝ) := by
    exact_mod_cast (show R ≤ 64 * (R/32) by omega)
  have hx : 0 < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp := positive (in_band β.property) R
  have hk := slidingConstant_pos
  change c * (X β R / (R : ℝ)^3) ≤ _ at hl
  calc
    _ ≤ fraction c * (54 * slidingConstant * (R : ℝ)^3 * X β R) :=
      mul_le_mul_of_nonneg_left (variance_upper β (by omega)) (fraction_pos hc).le
    _ = ((R : ℝ) / 64)^6 * (c * (X β R / (R : ℝ)^3)) := by
      unfold fraction
      field_simp
    _ ≤ ((R/32 : ℕ) : ℝ)^6 * axial (XY.freeState β) R := by
      refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) hl (by positivity) (by positivity)
      linarith
    _ ≤ _ := shell_lower β (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Deficit
end
