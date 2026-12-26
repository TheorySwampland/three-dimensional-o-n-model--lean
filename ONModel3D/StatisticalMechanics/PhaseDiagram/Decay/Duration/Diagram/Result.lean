module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Setting
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Compensate
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Bound

/-! The factorial window estimate, nullcone/diagram.md (1) in the all-double case,
applied to nullcone/weight.md (8). Prescribing the permutation costs a single factorial.
The sum over the cyclic orders of the remaining marks is separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}


open Finset
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Tensor (corner)

variable {m : Fin N} {L : ℝ}

theorem density_factorial {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (n : ℕ) :
    2 ^ n * (C ^ n * (n : ℝ) ^ n) / c ^ n ≤
      (2 * C / c * Real.exp 1) ^ n * n.factorial := by
  have h1 := (div_le_iff₀ (by positivity)).mp (Diagram.factorial_cost n)
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity))
      (by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow, div_pow, mul_pow]
  ring

/-- The pointwise bound in a fixed box, uniform in the number of marks. -/
theorem point_factorial (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hL : Low i j ν) (hP : Chain.Pinch i j ν) (hα : Chain.Positive i j ν)
    (hbox : 1 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ PointBound h i j L (fun n => B ^ n * n.factorial) := by
  obtain ⟨C, hC, hU⟩ := Diagram.uniform h hij hL hP hα hbox
  obtain ⟨c, hc, hD⟩ := Diagram.compensate hij.symm hm hjm hbox
  refine ⟨2 * C / c * Real.exp 1, by positivity, fun n => ⟨by positivity, ?_⟩⟩
  intro p hp hd σ hσ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact .of_forall fun R => by simp [density_empty h hij]
  have hs (v) : p v ≠ p (σ v) := fun he => hp v (σ v) (hσ v).symm 0 (by rw [he])
  obtain ⟨f, g, hf, hg, hgf, hw, he⟩ := hD n hn p σ hs hd
  filter_upwards [hU n hn p hp hd f g hf hg hgf hw] with R hR
  have h0 : 0 ≤ ∏ v, ‖p v - p (σ v)‖⁻¹ := prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (density_factorial hC hc n) h0)
  rw [div_mul_eq_mul_div, le_div_iff₀' (pow_pos hc n)]
  exact (mul_le_mul_of_nonneg_right he (density_nonneg h hij R _ σ)).trans
    ((density_edge h hij (fun l => (hf l).le) R _ σ p).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by positivity)) h0))

theorem two_more {B : ℝ} (hB : 0 < B) (p : ℕ) :
    B ^ (p + 2) * (p + 2).factorial * 2 ^ (p + 2) ≤
      (max (B * 2) 1 ^ 2 * 4) ^ (p + 1) * p.factorial := by
  have h1 : (B * 2) ^ (p + 2) ≤ (max (B * 2) 1 ^ 2) ^ (p + 1) := by
    rw [← pow_mul]
    exact (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _).trans
      (pow_le_pow_right₀ (le_max_right _ _) (by omega))
  have h2 : ((p + 2 : ℕ) : ℝ) ≤ 2 ^ (p + 1) := by
    exact_mod_cast (show p + 2 ≤ 2 ^ (p + 1) from Nat.lt_two_pow_self)
  have h3 : ((p + 2 : ℕ) : ℝ) * (p + 1 : ℕ) ≤ 4 ^ (p + 1) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    exact mul_le_mul h2 ((Nat.cast_le.mpr (by omega : p + 1 ≤ p + 2)).trans h2)
      (by positivity) (by positivity)
  rw [mul_right_comm, ← mul_pow, Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_mul, ← mul_assoc, ← mul_assoc, mul_assoc ((B * 2) ^ _),
    mul_pow (max (B * 2) 1 ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h3 (by positivity) (by positivity))
    (by positivity)

/-- Window bound per permutation. The two distinguished marks have been absorbed in the
exponential base so the remaining `p` cost `p!` up to that base. -/
theorem cell_factorial (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hm : m ≠ i)
    (hjm : j ≠ m) (hF : Chain.IsFree i j ν) (hL : Low i j ν) (hP : Chain.Pinch i j ν)
    (hα : Chain.Positive i j ν) (D : ℕ) :
    ∃ H : ℕ → ℝ, (∀ n, 0 < H n) ∧ CellBound h i j D H ∧
      ∃ C : ℝ, 0 < C ∧ ∀ p : ℕ, H (p + 2) ≤ C ^ (p + 1) * p.factorial := by
  obtain ⟨B, hB, hH⟩ := point_factorial h hij hm hjm hL hP hα
    (L := 6 * D + 1) (by linarith [Nat.cast_nonneg (α := ℝ) D])
  exact ⟨_, fun n => mul_pos (hH n).1 (by positivity), cell_bound_of_point h hij hm hjm hF hL hH,
    max (B * 2) 1 ^ 2 * 4, by positivity, two_more hB⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
