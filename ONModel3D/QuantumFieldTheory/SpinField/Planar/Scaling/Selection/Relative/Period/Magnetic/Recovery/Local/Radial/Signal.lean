module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Radial.Product
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Ring.GeomSum

/-! Causal feedback with bounded rows has positive convergence
radius, even when the resolved readings are known only shellwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial

open Filter Set Finset
open scoped Topology NNReal ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℕ → ℝ} {s : ℝ} {D : ℝ → ℝ} {Y : ℝ → E}


variable {ι : Type} [Fintype ι] {A : ι → ι → ℕ → ℝ} {u w : ι → ℕ → ℝ}


theorem uniform {κ : Type} [Fintype κ] {v : κ → ℕ → ℝ} (hv : ∀ j, fast (v j)) :
    ∃ C, 0 ≤ C ∧ ∀ j n, ‖v j n‖ ≤ C := by
  choose c hc using fun j => (hv j).bound
  have hn (j) : 0 ≤ c j := (norm_nonneg _).trans (hc j 0)
  exact ⟨∑ j, c j,Finset.sum_nonneg fun j _ => hn j,
    fun j n => (hc j n).trans (single_le_sum (fun i _ => hn i) (mem_univ _))⟩

theorem signal {C R : ℝ} (hr : 0 ≤ R)
    (hu : ∀ i n, ‖u i n‖ ≤ C) (hA : ∀ i j n, ‖A i j n‖ ≤ R)
    (h : ∀ i n, w i n = u i n + ∑ j, delay (A i j) (w j) n) :
    ∀ n i, ‖w i n‖ ≤ C * ((Fintype.card ι:ℝ)*R+1)^n := by
  let r := (Fintype.card ι:ℝ)*R+1
  have hp : 0 < r := by unfold r; positivity
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i
    rw [h]
    have he (j : ι) : ‖delay (A i j) (w j) n‖ ≤ R*C*∑ k ∈ Finset.range n, r^k := by
      rw [← Finset.sum_range_reflect (fun k => r^k) n,Finset.mul_sum]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k hk => ?_)
      have hk' := Finset.mem_range.mp hk
      rw [norm_mul,mul_assoc,show n-1-k = n-(k+1) by omega]
      exact mul_le_mul (hA i j k) (ih _ (by omega) j) (norm_nonneg _) hr

    refine (norm_add_le _ _).trans ((add_le_add (hu i n)
      ((norm_sum_le _ _).trans (sum_le_sum fun j _ => he j))).trans_eq ?_)
    rw [sum_const,card_univ,nsmul_eq_mul]
    have hg : (Fintype.card ι:ℝ)*R*(∑ k ∈ Finset.range n, r^k) = r^n - 1 := by
      rw [show (Fintype.card ι:ℝ)*R = r - 1 from (add_sub_cancel_right _ _).symm,
        mul_comm,geom_sum_mul]
    change _ = C*r^n
    linear_combination C * hg

theorem signal_absolute (hu : ∀ i, fast (u i)) (hA : ∀ i j, fast (A i j))
    (h : ∀ i n, w i n = u i n + ∑ j, delay (A i j) (w j) n) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, Summable fun n => ‖term (w i) t n‖ := by
  obtain ⟨C,_,hC⟩ := uniform hu
  obtain ⟨R,hr,hR⟩ := uniform (v := fun ij : ι × ι => A ij.1 ij.2)
    (fun _ => hA _ _)
  let r := (Fintype.card ι:ℝ)*R+1
  have hp : 0 < r := by unfold r; positivity
  have hh := signal hr hC (fun i j => hR (i,j)) h
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) (inv_pos.mpr hp)] with t ht i
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs] at ht
  refine absolute (C := C) (fun n => ?_) ht
  refine le_trans (mul_le_mul_of_nonneg_right (hh n i) (pow_nonneg (inv_nonneg.mpr hp.le) n)) ?_
  change C*r^n*r⁻¹^n ≤ C
  rw [mul_assoc,← mul_pow,mul_inv_cancel₀ hp.ne',one_pow,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Radial
end
