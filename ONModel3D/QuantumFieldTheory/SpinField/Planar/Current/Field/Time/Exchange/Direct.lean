module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange.Erase

/-! Read a physical line by subtracting the term in which the first
path exits at the field. The field radius is positive, while any
physical radius may vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange

open NonGaussian Bridge Sector
open Scaling.Thermal.Length
open Trail (Weight Radius token line)
open Time.Weak (point)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {f : I → ℝ} (hf : 0 ≤ f) {u : ℝ}

theorem field_eq (hu : 0 ≤ u) (q : Radius I) (i : I) :
    u * endAt G f i (partition G hf u) q =
      partition G hf u q * response (attach G hf) (Source.table q.val u) (some i) none := by
  rw [← smul_eq_mul,← ContinuousMap.smul_apply,← one_field G hf hu,tag_eq]
  unfold token
  rw [residual_single]

theorem marked_eq (hu : 0 < u) (hu' : u ≤ 1) (q : Radius I) (x i : I) :
    u * line G x i (endAt G f i (partition G hf u)) q =
      partition G hf u q * point (attach G hf) (Source.table q.val u) (some x) none (some i) := by
  rw [point_eq G hf hu hu',mul_div_cancel₀ _ (partition_pos G hf u q).ne',mul_comm]
  rfl

theorem direct_eq (hu : 0 < u) (q : Radius I) (z i : I) :
    let W := attach G hf
    let Q := Source.table q.val u
    line G z i (partition G hf u) q = partition G hf u q *
      (response W Q (some z) (some i) - pairResponse W Q (some z) (some i) none / u) := by
  have h₁ := extract_one G hf hu.le 0 z i
  rw [zero_add,tag_zero,zero_add,tag_comm G hf (token none)] at h₁
  have h₂ := extract_field G hf hu.le (token (some i)) (token none)
    (by intro y; simp [token]) z
  have h₃ := congrArg (fun F : Weight I => F q) h₁
  have h₄ := congrArg (fun F : Weight I => F q) h₂
  rw [tag_eq,ContinuousMap.add_apply] at h₃
  rw [tag_eq,ContinuousMap.smul_apply,smul_eq_mul] at h₄
  simp only [token,residual_single,residual_pair _ (Source.table_nonneg q.property.1 hu.le)] at h₃ h₄
  dsimp only
  rw [mul_sub,← mul_div_assoc, h₄,mul_div_cancel_left₀ _ hu.ne']
  exact eq_sub_of_add_eq h₃.symm

theorem direct_lower (hu : 0 < u) (q : Radius I) (z i : I) :
    let W := attach G hf
    let Q := Source.table q.val u
    let m := fun j => response W Q (some j) none
    partition G hf u q * (response G q.val i z - m i * m z / u) ≤
      line G z i (partition G hf u) q := by
  dsimp only
  rw [direct_eq G hf hu,response_comm G q.val i z]
  refine mul_le_mul_of_nonneg_left (sub_le_sub (response_le G hf hu.le q.val z i)
    (div_le_div_of_nonneg_right ?_ hu.le)) (partition_pos G hf u q).le
  rw [mul_comm,response_comm _ _ (some i) none]
  exact pairResponse_le_product _ (Source.table_nonneg q.property.1 hu.le) _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Exchange
