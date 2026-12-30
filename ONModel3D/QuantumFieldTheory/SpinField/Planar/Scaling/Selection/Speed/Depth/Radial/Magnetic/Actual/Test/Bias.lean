module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Correction.Column
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! In the common test norm the clipping bias is bounded by any
chosen report moment. The spatial polynomial is paid only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test

open Filter Reference Meet Meet.Reading Meet.Clipping Finset
open scoped Classical

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {p q : Letters A}
    (Q : Sample (tests A) q) (P : Sample (tests A) p)

theorem increment (p : Letters A) (f : Space A) (n : ℕ) (x : ↥(cubes.box (n+1)) → A) :
    |(Q.tower p cubes).increment n x f| ≤ 2 * (‖f‖ / weight n) := by
  let g := f - finite n f
  obtain ⟨N,hN,he⟩ := ((eventually_gt_atTop n).and (eventually_finite g)).exists
  have hb (y : ↥(cubes.box N) → A) : |restrict N g y| ≤ ‖f‖ / weight n :=
    (Real.norm_eq_abs _).symm.le.trans (((read g).norm_coe_le_norm _).trans (tail n f))
  have hz : (Q.tower p cubes).increment n x (finite n f) = 0 :=
    Correction.increment_zero Q p cubes le_rfl (restrict n f) x
  have ht : |(Q.tower p cubes).increment n x (finite N g)| ≤ 2 * (‖f‖ / weight n) :=
    Correction.increment_bound Q p cubes hN hb x
  rw [he,show g = f - finite n f from rfl,map_sub,hz,sub_zero] at ht
  exact ht

theorem full {N : ℕ} {f : Space A} (he : finite N f = f) :
    (Q.tower p cubes).full N f = P.law f - Q.law f := by
  have h := Correction.full Q p cubes (restrict N f)
  change (Q.tower p cubes).full N (finite N f) = _ - Q.law (finite N f) at h
  rw [he] at h
  refine h.trans (congrArg (· - Q.law f) ?_)
  have ht := congrArg P.law he
  rw [finite,Tests.expand,map_sum] at ht
  refine Eq.trans ?_ ht
  refine sum_congr rfl fun x _ => ?_
  rw [map_smul,smul_eq_mul,P.law_word,mul_comm]

variable {w : ℕ → ℝ} {C D : ℝ} (H : (Q.tower p cubes).Control w C)

/-- The clipping correction is a finite telescoping sum on each test. -/
theorem estimate (P : Sample (tests A) p) (H : (Q.tower p cubes).Control w C)
    (k : ℕ) (f : Space A) {N : ℕ} (he : finite N f = f) :
    |(Correction.signed Q H - P.law) f| ≤
      ∑ n ∈ range N, 2 * 3 ^ k * (2 * (‖f‖ / weight n)) *
        ((Q.tower p cubes).law (n+1)).moment k := by
  let T := Q.tower p cubes
  have hz (n : ℕ) (hn : n ∉ range N) : T.piece n f = 0 := by
    rw [← he,Tower.piece_apply,value]
    refine sum_eq_zero fun x _ => ?_
    have hu : T.increment n x (finite N f) = 0 :=
      Correction.increment_zero Q p cubes (le_of_not_gt (mt mem_range.mpr hn)) _ x
    rw [hu,mul_zero]
  rw [_root_.sub_apply,Correction.signed,_root_.add_apply,
    show Q.law f + H.correction f - P.law f =
      H.correction f - (P.law f - Q.law f) by abel,← full Q P he,H.apply,tsum_eq_sum hz,
    ← Tower.telescope,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n _ => ?_)
  rw [Tower.piece_apply]
  exact Clipping.bias _ _ (fun x _ => increment Q p f n x) k

theorem bias (P : Sample (tests A) p) (H : (Q.tower p cubes).Control w C)
    (a k : ℕ) (hD : 0 ≤ D)
    (hm : ∀ n, ((Q.tower p cubes).law (n+1)).moment k ≤ ((1 + (n : ℝ)) ^ a * D) ^ k) :
    ‖Correction.signed Q H - P.law‖ ≤ 4 * 3 ^ k * cost (a*k) * D ^ k := by
  have := cost_nonneg (a*k)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  obtain ⟨N,hN⟩ := (eventually_finite f).exists
  rw [Real.norm_eq_abs]
  refine (estimate Q P H k f hN).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sum_le (a*k) N) (by positivity : 0 ≤ (4:ℝ) * 3 ^ k))
        (by positivity : 0 ≤ D ^ k)) (norm_nonneg f)))
  rw [mul_sum,sum_mul,sum_mul]
  refine sum_le_sum fun n _ => ?_
  have hn := weight_pos n
  refine (mul_le_mul_of_nonneg_left (hm n) (by positivity)).trans_eq ?_
  rw [pow_mul,mul_pow]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Test
end
