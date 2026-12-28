module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Exterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Power.Moment

/-! At every scale the single-charge comparison already gives a
strict power beyond one half from the twist bound alone. This
estimate does not require any one-root field trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Prediction (Probe)
open Stress.Fixed (IsBoundedObservable IsScalarProbe prediction predictionWall gibbsAverage)
open Stress.Fixed.Construction (freeCube prediction_wall wall_dependsOn)
open scoped ComplexConjugate

variable {l m : ℕ} {Y : Probe} {x : Site} {i : Fin 2}

open Stress.Fixed (prediction_nonneg)
open Stress.Fixed.Construction.WallGate
variable {N : ℕ} {K C σ : ℝ}

private theorem out_norm (hm : 0 < m) {y : Site} (hy : y ∉ box (m-1)) : (m:ℝ) ≤ ‖y‖ := by
  by_contra! hh
  refine hy ((Pressure.box_mem_iff _ _).mpr fun i => ?_)
  have hu := (norm_le_pi_norm y i).trans_lt hh
  rw [Int.norm_eq_abs] at hu
  have hi : |y i| < (m:ℤ) := by exact_mod_cast hu
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hi
  omega

private theorem far (h : Thin.PowerOne σ C K) (hl : 1 ≤ l) (hm : l < m)
    (hsep : K * l ≤ m) (N : ℕ) :
    score l m N ≤ 16 * C * ((l:ℝ)/m)^σ := by
  let T := box N \ box (m-1)
  have ht := h l m hl hsep 0 (box N) (box l) T
    (fun x hx => by rw [sub_zero]; exact mem_box_norm.mp hx)
    (fun y hy => by rw [sub_zero]; exact out_norm (by omega) (Finset.mem_sdiff.mp hy).2)
  have hd : Disjoint T (box l) := by
    refine Finset.disjoint_left.mpr fun x hx hu => ?_
    exact (Finset.mem_sdiff.mp hx).2 (Cut.box_subset (by omega : l ≤ m-1) hu)
  have he : region (box N) T = outside m N := by
    ext x
    simp only [mem_region,T,Finset.mem_sdiff,x.property,true_and,outside_iff]
  rw [mul_assoc]
  by_cases hc : C * ((l:ℝ)/m)^σ ≤ 1/8
  · have hw := Thin.wire_le hd (Angle.uniformCross_swap ht) hc
    rw [Thin.wire,he] at hw
    exact hw
  exact (score_le l m N).trans (by linarith only [not_le.mp hc])

theorem score_power (h : Thin.PowerOne σ C K) (hs : 0 < σ) (hl : 1 ≤ l)
    (hm : l < m) (N : ℕ) :
    score l m N ≤ max (16*C) (max 1 K ^ σ) * ((l:ℝ)/m)^σ := by
  rcases le_or_gt (K*l) (m:ℝ) with hk | hk
  · exact (far h hl hm hk N).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr (hl.trans hm.le)
  have hh : 0 ≤ max 1 K := zero_le_one.trans (le_max_left ..)
  refine (score_le l m N).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))
  rw [← Real.mul_rpow hh (by positivity), ← mul_div_assoc]
  exact Real.one_le_rpow ((one_le_div hp).mpr
    (hk.le.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)))) hs.le

theorem charge_power (ht : Current.BoundedTwist) :
    ∃ σ C : ℝ, 1/2 < σ ∧ 0 < C ∧ ∀ l m : ℕ, 1 ≤ l → l ≤ m →
      ∀ Y : Probe, IsScalarProbe Y → DependsOn Y (box (l/2) : Set Site) →
      ∀ x ∈ box (l/2), ∀ i : Fin 2, prediction (leg Y x i) m ≤
        C * ((l:ℝ) / m) ^ σ * prediction (leg Y x i) l := by
  obtain ⟨σ,C,K,hσ,hC,_,hp,_⟩ := Thin.power ht
  obtain ⟨B,hB,hb⟩ := Prediction.pin ht
  let D := max (16*C) (max 1 K ^ σ)
  refine ⟨σ,max 1 (D*(2*B)),hσ,by positivity,?_⟩
  intro l m hl hm Y hY hs x hx i
  have hf := prediction_nonneg (leg Y x i) l
  have hz : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  rcases hm.eq_or_lt with rfl | hm
  · rw [div_self hz.ne',Real.one_rpow,mul_one]
    exact le_mul_of_one_le_left hf (le_max_left ..)
  have ha := score_power hp (by linarith only [hσ]) hl hm (4*m)
  refine (wired_bound hB (hb l hl) hY hs hx hl hm i).trans ?_
  refine (mul_le_mul_of_nonneg_right ha (mul_nonneg (by positivity) hf)).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right 1 (D*(2*B))) (by positivity)) hf)
  unfold D
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Response.Vector
