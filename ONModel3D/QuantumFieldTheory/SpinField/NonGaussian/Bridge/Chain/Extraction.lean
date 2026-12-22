module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Extraction

/-! Disclose one ordinary chain when several labels remain. The full multiplicity of the negative label at the endpoint is retained after the last stay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

theorem endpoint_sum (T : I → (I → ℝ) → ℝ) (hT : ∀ i, Continuous (T i))
    (a : I) (h : History I) :
    (∑ b, ∫⁻ t, ENNReal.ofReal (T b (t 0)) ∂Walk.paths g a b h) = Walk.integral g T a h := by
  simp_rw [Walk.paths_eval g _ _ _ (f := fun t => ENNReal.ofReal (T _ (t 0)))
    (((hT _).measurable.comp (measurable_pi_apply 0)).ennreal_ofReal)]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine tsum_congr fun w => ?_
  rw [Finset.sum_eq_single_of_mem (finish a w) (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  · exact fun _ _ h => ite_eq_right (Ne.symm h)

theorem read_tagged (hq : 0 ≤ q) (a : I) (p n : I → ℕ) :
    (∑ b, ∫⁻ t, ENNReal.ofReal (vacuum g (t 0) * Sector.terminal g (t 0) p n b)
      ∂Walk.paths g a b (initial q)) = ENNReal.ofReal (tagged g q (p + Pi.single a 1) n) := by
  let T (i : I) (r : I → ℝ) := vacuum g r * Sector.terminal g r p n i
  have ht (i) : Continuous (T i) := (continuous_vacuum g).mul (Sector.continuous_terminal g p n i)
  rw [endpoint_sum g T ht]
  exact Walk.integral_eq g ht (F := fun i r => tagged g r (p + Pi.single i 1) n)
    (fun i => continuous_tagged g _ _)
    (fun i r _ _ => mul_nonneg (vacuum_pos _ _).le (Sector.terminal_nonneg _ _ _ _ _))
    (fun i r _ _ => by rw [tagged_eq]; exact mul_nonneg (vacuum_pos _ _).le (residual_nonneg ..))
    (fun i r hr _ => tagged_terminal_step g r hr p n i) a (initial q) hq le_rfl

theorem extract (hq : 0 ≤ q) (a : I) (p n : I → ℕ) :
    residual g q (p + Pi.single a 1) n =
      ∑ b, (n b:ℝ) * ∫ t, residual g (t 0) p (n - Pi.single b 1) ∂Marked.law g q a b := by
  let F (b : I) (t : History I) := ENNReal.ofReal (vacuum g (t 0) * Sector.terminal g (t 0) p n b)
  let U (b : I) := ∫⁻ t, F b t ∂Walk.paths g a b (initial q)
  have h : (∑ b, U b) = ENNReal.ofReal (tagged g q (p + Pi.single a 1) n) :=
    read_tagged g hq a p n
  have hu (b : I) (_ : b ∈ Finset.univ) : U b ≠ ⊤ :=
    ne_top_of_le_ne_top (h.symm ▸ ENNReal.ofReal_ne_top)
      (Finset.single_le_sum (f := U) (fun _ _ => zero_le) (Finset.mem_univ b))
  have hp : 0 ≤ tagged g q (p + Pi.single a 1) n := by
    rw [tagged_eq]; exact mul_nonneg (vacuum_pos _ _).le (residual_nonneg ..)
  rw [Sector.residual,← ENNReal.toReal_ofReal hp,← h,ENNReal.toReal_sum hu,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ht : Measurable (fun t : History I => Sector.terminal g (t 0) p n b) :=
    (Sector.continuous_terminal g p n b).measurable.comp (measurable_pi_apply 0)
  exact (Marked.law_read g a b (q := q) ht (fun _ => Sector.terminal_nonneg ..)).symm.trans
    (integral_const_mul _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
