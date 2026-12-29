module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route.Edge

/-! Increasing one edge by one unit costs at most an arbitrarily small
power of the old covariance. The constant is independent of the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Thermal Thermal.Heat
open Thermal.Bond.Single.Germ
open NonGaussian (betaChi)
open Filter MeasureTheory
open scoped Topology

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq E]
    {A : E → ℝ} {β δ H : ℝ}

theorem ceiling (q : E → Charge I) (hA : ∀ j, 0 ≤ A j) (p r : Charge I) (i : E)
    {t : ℝ} (ht : 0 ≤ t) :
    mass q (A+t • tag i) p r ≤ partition q A 1 ^ 2 * Real.exp t ^ 2 := by
  let d := t • tag i
  have hd (j : E) : 0 ≤ d j := mul_nonneg ht (tag_nonneg i j)
  have hs : ∑ j, d j = t := by simp [d,tag]
  have hp := (partition_bounds q (A+d) hd 1 (t := 1) ⟨zero_le_one,le_rfl⟩).1
  have he : decrease (A+d) d 1 = A := by funext j; simp [decrease]
  rw [he,hs,Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_comm] at hp
  rw [mass,← mul_pow]
  refine (mul_le_of_le_one_right (sq_nonneg _) (mark_mem q ?_ p r).2).trans ?_
  · intro j
    exact add_nonneg (hA j) (hd j)
  exact pow_le_pow_left₀ (XY.partition_pos q (A+d) 1).le hp _

private theorem factor {Z X U a b : ℝ} (hZ : 0 < Z) (hX : 0 ≤ X) (hU : 0 ≤ U)
    (hd : 0 < δ) (hb : b ≤ Z * U) (hb' : 0 ≤ b)
    (h : a ≤ 2 * ((Z*X)^(1-δ) * b^δ)) :
    a ≤ Z * (2 * U^δ * X^(1-δ)) := by
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hb' hb hd.le) (Real.rpow_nonneg (mul_nonneg hZ.le hX) _)) zero_le_two).trans_eq ?_
  rw [Real.mul_rpow hZ.le hX,Real.mul_rpow hZ.le hU]
  have he : Z^(1-δ) * Z^δ = Z := by rw [← Real.rpow_add hZ,sub_add_cancel,Real.rpow_one]
  calc
    _ = (Z^(1-δ) * Z^δ) * (2 * U^δ * X^(1-δ)) := by ring
    _ = _ := by rw [he]

theorem shifted (q : E → Charge I) (p r : Charge I) (i : E)
    (hβ : 0 < β) (hd : 0 < δ) (hd' : δ < 1)
    (hH : β ≤ H) (hm : 2*(β+1) ≤ β^(1-δ) * H^δ) :
    let A : E → ℝ := fun _ => β
    mass q (A+tag i) p r ≤ partition q A 1 ^ 2 *
      (2 * (Real.exp (H-β) ^ 2)^δ * (mark (XY.fourier q A) p r)^(1-δ)) := by
  intro A
  let B := A - β • tag i
  have hA (j : E) : 0 ≤ A j := hβ.le
  have hB (j : E) : 0 ≤ B j := by
    simp only [B,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,A,tag]
    split <;> simp [hβ.le]
  have hs := (series q hB (tag_nonneg i) p r).bound hβ (by positivity)
    (hβ.trans_le hH) hd hd' hm
  have hshort : B + (β+1) • tag i = A + tag i := by
    rw [add_smul,one_smul,← add_assoc,show B + β • tag i = A from sub_add_cancel ..]
  have hlong : B + H • tag i = A + (H-β) • tag i := by
    rw [sub_smul]
    unfold B
    abel
  have hbase : B + β • tag i = A := sub_add_cancel ..
  rw [hshort,hlong,hbase] at hs
  refine factor (sq_pos_of_pos (XY.partition_pos q A 1)) (mark_mem q hA p r).1
    (sq_nonneg _) hd (ceiling q hA p r i (sub_nonneg.mpr hH)) ?_ hs
  exact mul_nonneg (sq_nonneg _) (mark_mem q (fun j =>
    add_nonneg (hA j) (mul_nonneg (sub_nonneg.mpr hH) (tag_nonneg i j))) p r).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Route
end
