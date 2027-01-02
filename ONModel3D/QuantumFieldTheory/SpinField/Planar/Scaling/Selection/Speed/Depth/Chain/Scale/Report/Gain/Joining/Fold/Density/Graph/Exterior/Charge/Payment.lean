module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Cutoff
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One coefficient bound covers an entire finite jet. Two extra powers of the speed absorb the logarithmic number of retained shells and one leftover constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Finset Meet Network Selection.Path Selection.Path.Series
open scoped Topology Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {C K : ℝ}
    {Y : Family ℕ X E}

theorem coefficients (hy : BoundedCoeff l Y) (k : ℕ) :
    ∃ A ≥ (0:ℝ), ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ i ≤ k,
      ‖Y s i (fun _ => x)‖ ≤ A := by
  obtain ⟨a,ha,h⟩ := uniform_coeff hy
  refine ⟨∑ i ∈ range (k+1), a i, sum_nonneg fun i _ => (ha i).le,?_⟩
  filter_upwards [(eventually_all_finset (range (k+1))).mpr fun i _ => h i]
    with s hs x hx i hi
  have ht := mem_range_succ_iff.mpr hi
  exact (hs i ht x).trans ((mul_le_of_le_one_right (ha i).le
    (pow_le_one₀ (norm_nonneg _) hx)).trans
      (single_le_sum (f := a) (fun i _ => (ha i).le) ht))

theorem absorb (hw : PositiveScale l w) (C : ℝ) (M : ℕ) :
    ∀ᶠ s in l, C * w s ^ (M+1) ≤ w s ^ M := by
  have h := hw.zero.const_mul C
  rw [mul_zero] at h
  filter_upwards [hw.pos,h.eventually_le_const zero_lt_one] with s hs hc
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos hs _).le hc

theorem payment (hw : PositiveScale l w) (hC : 0 ≤ C) (hK : 0 ≤ K) (M : ℕ) :
    ∀ᶠ B : ℕ in atTop, ∀ᶠ s in l,
      C * (3/4)^depth w B s + depth w B s * (K * w s^(M+2)) ≤ w s^M := by
  have hr : (3/4:ℝ) ∈ Set.Ioo 0 1 := by constructor <;> norm_num
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (cutoff hw hr hC (M+1))] with B hb
  filter_upwards [hw.pos,hw.upper_depth B,hb,absorb hw (1+(B+1:ℝ)*K) M]
    with s hs hu ht he
  have h₁ : window w s * w s ≤ 1 := by
    have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at hz
    refine (mul_le_mul_of_nonneg_right (show window w s ≤ (w s)⁻¹ by
      unfold window; linarith) hs.le).trans_eq (inv_mul_cancel₀ hs.ne')
  have h₂ : (depth w B s:ℝ) * w s ≤ B+1 := by
    refine (mul_le_mul_of_nonneg_right hu hs.le).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right (by positivity) h₁
  refine le_trans ?_ he
  rw [add_mul,one_mul]
  refine add_le_add (ht _ (lower_depth w B s)) ?_
  rw [show M+2 = M+1+1 from rfl,pow_succ _ (M+1)]
  exact le_trans (le_of_eq (by ring :
    (depth w B s:ℝ) * (K * (w s^(M+1) * w s)) =
      (depth w B s * w s) * K * w s^(M+1)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hK) (by positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
