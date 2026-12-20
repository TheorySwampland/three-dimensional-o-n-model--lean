module

public import ONModel3D.StatisticalMechanics.Directional.Moment
public import ONModel3D.StatisticalMechanics.Directional.Contraction
public import ONModel3D.StatisticalMechanics.Directional.Fiber
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exact squared norm of the edge kernel before the hyperbolic tangent.
This is the trace computation of ising-ii/random.md (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open scoped InnerProductSpace

variable {N : ℕ+}

def kappa (N : ℕ+) (β : ℝ) := β * Real.sqrt (N.val+8 : ℝ) / ((N.val:ℝ)*(N.val+2))

def edge (β : ℝ) (x y : Spin N) (a b : Dir N) :=
  β * height (dir a) x * height (dir b) y * |⟪(dir a).val,(dir b).val⟫_ℝ|

theorem kappa_nonneg (N : ℕ+) {β : ℝ} (hb : 0 ≤ β) : 0 ≤ kappa N β := by
  unfold kappa
  positivity

theorem edge_nonneg {β : ℝ} (hb : 0 ≤ β) (x y : Spin N) (a b : Dir N) :
    0 ≤ edge β x y a b := by unfold edge height; positivity

theorem height_mean (s : Spin N) :
    (∑ a : Dir N, freq a * height (dir a) s ^ 2) = 1/(N.val:ℝ) := by
  simp only [height,sq_abs]
  exact contract_second freq dir s second

theorem height_cross (s t : Spin N) :
    (∑ a : Dir N, freq a * height (dir a) s ^ 2 * height (dir a) t ^ 2) =
      (1+2*⟪s.val,t.val⟫_ℝ^2)/((N.val:ℝ)*(N.val+2)) := by
  simp only [height,sq_abs]
  exact contract_fourth freq dir s t (fourth s)

private theorem inner_sum (β : ℝ) (x y : Spin N) (a : Dir N) :
    (∑ b : Dir N, freq b * (edge β x y a b)^2) =
      (β * height (dir a) x)^2 *
        ((1 + 2 * height (dir a) y^2) / ((N.val:ℝ)*(N.val+2))) := by
  have h := height_cross y (dir a)
  rw [real_inner_comm, ← sq_abs ⟪(dir a).val,y.val⟫_ℝ] at h
  change _ = (β * height (dir a) x)^2 *
    ((1 + 2 * |⟪(dir a).val,y.val⟫_ℝ|^2) / _)
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [edge, real_inner_comm (dir b).val (dir a).val]
  unfold height
  ring

theorem edge_mean (β : ℝ) (x y : Spin N) :
    (∑ a : Dir N, freq a * ∑ b : Dir N, freq b * (edge β x y a b)^2) =
      β^2 * (N.val+4+4*⟪x.val,y.val⟫_ℝ^2) / ((N.val:ℝ)*(N.val+2))^2 := by
  let D := (N.val:ℝ)*(N.val+2)
  have he (a : Dir N) : freq a * (∑ b : Dir N, freq b * (edge β x y a b)^2) =
      β^2 / D * (freq a * height (dir a) x ^ 2 +
        2 * (freq a * height (dir a) x ^ 2 * height (dir a) y ^ 2)) := by
    rw [inner_sum]
    unfold D
    ring
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,height_mean,height_cross]
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  unfold D
  field_simp
  ring

theorem edge_le (β : ℝ) (x y : Spin N) :
    (∑ a : Dir N, freq a * ∑ b : Dir N, freq b * (edge β x y a b)^2) ≤ (kappa N β)^2 := by
  have h : |⟪x.val,y.val⟫_ℝ| ≤ 1 := by
    simpa only [norm_eq_of_mem_sphere,one_mul] using abs_real_inner_le_norm x.val y.val
  have hs : |⟪x.val,y.val⟫_ℝ|^2 ≤ 1 := pow_le_one₀ (abs_nonneg _) h
  rw [sq_abs] at hs
  rw [edge_mean,kappa,div_pow,mul_pow β,Real.sq_sqrt (by positivity)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hs])
    (sq_nonneg _)) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
