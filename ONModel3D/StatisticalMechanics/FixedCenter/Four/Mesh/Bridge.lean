module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Linear
import Mathlib.Tactic

/-! The two time rows selected at a mesh interval. The reverse row has zero
inner product with every position at and beyond the right endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh

open MeasureTheory ProbabilityTheory

open Finset
variable {ι : Type} {m : ℕ} {Δ b r : ℝ}

def before (k : ℕ) (l : Fin m) : ℝ := if l.val < k then 1 else 0

def bridge (j l : Fin m) : ℝ :=
  before j.val l - (j.val:ℝ)/(j.val+1:ℝ)*before (j.val+1) l

theorem row_before (k : ℕ) : row (m := m) (ι := ι) (before k) = fun W => X W k := by
  ext W i
  simp only [row,X_apply,before,ite_mul,one_mul,zero_mul,sum_filter]

theorem row_bridge (j : Fin m) :
    row (ι := ι) (bridge j) = fun W => residual W j := by
  ext W i
  unfold residual
  have ha (k : ℕ) : X W k i = row (before k) W i := by rw [row_before]
  rw [ha,ha]
  simp only [row,bridge,sub_mul,sum_sub_distrib,mul_assoc,← Finset.mul_sum]

theorem before_inner {a b : ℕ} (ha : a ≤ m) (hab : a ≤ b) :
    (∑ l : Fin m, before b l * before a l) = a := by
  have hx (l : Fin m) : before b l * before a l = before a l := by
    by_cases h : l.val < a
    · simp [before,h,h.trans_le hab]
    simp [before,h]
  simp only [hx]
  simp only [before,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Fin.card_filter_val_lt,
    min_eq_right ha]

theorem before_sq {k : ℕ} (hk : k ≤ m) :
    (∑ l : Fin m, before k l^2) = k := by
  simpa only [sq] using before_inner hk le_rfl

theorem bridge_inner (j : Fin m) {k : ℕ} (hk : j.val+1 ≤ k) :
    (∑ l, before k l * bridge j l) = 0 := by
  simp only [bridge,mul_sub,sum_sub_distrib,
    mul_left_comm (before k _) ((j.val:ℝ)/(j.val+1:ℝ)),← Finset.mul_sum]
  rw [before_inner j.isLt.le (by omega), before_inner j.isLt hk]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity),sub_self]

theorem bridge_sq (j : Fin m) :
    (∑ l, (bridge j l)^2) = (j.val:ℝ)/(j.val+1:ℝ) := by
  let a := (j.val:ℝ)/(j.val+1:ℝ)
  have he (l) : bridge j l ^ 2 =
      before j.val l ^ 2 - (2*a) * (before (j.val+1) l * before j.val l) +
        a^2 * before (j.val+1) l ^ 2 := by
    unfold bridge a
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum]
  rw [before_sq j.isLt.le, before_inner j.isLt.le (Nat.le_succ _), before_sq j.isLt]
  push_cast
  unfold a
  field_simp
  ring

theorem map_X (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (hΔ : 0 < Δ)
    {k : ℕ} (hk : k ≤ m) :
    (law m ι Δ).map (fun W => X W k) = step ι (k * Δ) := by
  rw [← row_before, map_row hΔ, before_sq hk]

theorem map_residual [Fintype ι] [DecidableEq ι] (hΔ : 0 < Δ) (j : Fin m) :
    (law m ι Δ).map (fun W => residual W j) = step ι (j.val/(j.val+1:ℝ)*Δ) := by
  rw [← row_bridge, map_row hΔ, bridge_sq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh
end
