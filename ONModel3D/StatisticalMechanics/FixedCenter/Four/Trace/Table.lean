module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Conditional

/-! A single angular edge with its two arrow rates multiplied by
the same exponential, response/trace.md (1). The orthogonal exchange keeps
the original strength throughout the comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open QuantumFieldTheory.SpinField.Critical.Charge
open Large (prismMap uniform)
open Large.Plane (tablePartition charge coupling visibleExchange place radius shifted tableWeight)

variable {N : ℕ+} {T E : Type} [Fintype T] [Fintype E] [DecidableEq E] {i j : Fin N}

def bump (β : ℝ) (e : E) (w : ℝ) (k : E) : ℝ := if k = e then β * Real.exp w else β

theorem bump_weight (hij : i ≠ j) (u v : E → T) (β : ℝ) (a : E → ℝ) (e : E)
    (w : ℝ) (σ : T → Spin N) (z : T → Circle) :
    tableWeight (charge u v) (coupling i j u v (bump β e w) 0 σ) (Sum.elim a 0) z =
      Complex.exp (((β * (Real.exp w - 1) : ℝ) : ℂ) *
        bond i j (a e) (place hij σ z (u e)) (place hij σ z (v e))) *
      tableWeight (charge u v) (coupling i j u v (fun _ => β) 0 σ) (Sum.elim a 0) z := by
  let F (k : E) := ((radius i j (σ (u k)) * radius i j (σ (v k)) : ℝ) : ℂ) *
    shifted (charge u v (.inl k)) (a k) z
  have he (k : E) : (↑(bump β e w k) : ℂ) * F k =
      (if k = e then ((β * (Real.exp w - 1) : ℝ) : ℂ) * F e else 0) + (β : ℂ) * F k := by
    by_cases hk : k = e
    · subst k
      simp only [bump, ite_true]
      push_cast
      ring
    · simp [bump, hk]
  rw [tableWeight, tableWeight, ← Complex.exp_add, bond_place hij (a e) u v e]
  refine congrArg Complex.exp ?_
  simp only [Fintype.sum_sum_type, coupling, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    zero_mul, Complex.ofReal_zero, Finset.sum_const_zero, add_zero, Complex.ofReal_mul, mul_assoc]
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)] at hsum
  simpa only [F, Complex.ofReal_mul, mul_assoc] using hsum

variable [AddCommGroup T]

theorem table_bump_eq [DecidableEq T] (hij : i ≠ j) (β : ℝ) (p : Site →+ T) (t : ℝ)
    (e : T × Fin 3) (w : ℝ) :
    (∫ σ, table β p i j t (bump β e w) σ ∂prior T N) =
      (∫ σ, Complex.exp (((β * (Real.exp w - 1) : ℝ) : ℂ) *
        bond i j (t * uniform e) (σ e.1) (σ (Large.target p e))) *
        weight β p i j t σ ∂prior T N).re := by
  refine integral_table hij β p t (bump β e w)
    ((continuous_const.mul (continuous_bond i j _ _ _)).cexp.mul (continuous_weight β p i j t))
    (fun σ z => ?_)
  rw [weight_place hij, bump_weight hij, mul_assoc]

theorem table_le {n M : ℕ} [NeZero n] [NeZero M] {β w : ℝ} (hij : i ≠ j)
    (hβ : 0 ≤ β) (t : ℝ) (hn : Even n) (e : (ZMod n × ZMod M × ZMod M) × Fin 3) (hw : 0 ≤ w) :
    (∫ σ, table β (prismMap n M) i j t (bump β e w) σ ∂prior _ N) ≤
      Real.exp (β * Real.cosh (t * uniform e) * (Real.exp w - 1)) * Z β (prismMap n M) i j t := by
  have h := inserts i j β t hn e.1 (Large.target (prismMap n M) e)
  have hq := mul_nonneg hβ (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hw))
  have k := h.tilt_bond (continuous_weight β _ i j t) hij (t * uniform e) hq
  rw [table_bump_eq hij, mul_right_comm β (Real.cosh _) (Real.exp w - 1)]
  exact (Complex.re_le_norm _).trans k.norm_le

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
