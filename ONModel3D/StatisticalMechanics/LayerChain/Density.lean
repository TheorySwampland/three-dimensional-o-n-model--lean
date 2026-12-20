module

public import ONModel3D.StatisticalMechanics.LayerChain.Transition

/-! The finite product of row densities of center-plane/short.md, lines 9–14.
Integrating a terminal row preserves all earlier tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Stack

variable {N : ℕ+} (D : Stack N)

def density (n : ℕ) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => D.marginal (D.row 0 σ) * ∏ i ∈ Finset.range n,
    D.transition (D.row i σ, D.row (i+1) σ),
    (D.marginal.continuous.comp (D.continuous_row 0)).mul
      (continuous_finsetProd _ fun i _ =>
        D.transition.continuous.comp ((D.continuous_row i).prodMk (D.continuous_row (i+1))))⟩

theorem density_pos (n : ℕ) (σ : SpinConfiguration N) : 0 < D.density n σ :=
  mul_pos (D.marginal_pos _) (Finset.prod_pos fun _ _ => D.transition_pos _)

theorem density_zero (σ : SpinConfiguration N) : D.density 0 σ = D.marginal (D.row 0 σ) := by
  simp [density]

theorem density_succ (n : ℕ) (σ : SpinConfiguration N) :
    D.density (n+1) σ = D.density n σ * D.transition (D.row n σ, D.row (n+1) σ) := by
  simp only [density,ContinuousMap.coe_mk,Finset.prod_range_succ,mul_assoc]

theorem density_congr {n : ℕ} {σ τ : SpinConfiguration N}
    (h : ∀ i ≤ n, D.row i σ = D.row i τ) : D.density n σ = D.density n τ := by
  induction n with
  | zero => rw [density_zero,density_zero,h 0 le_rfl]
  | succ n ih =>
    rw [density_succ,density_succ,ih fun i hi => h i (Nat.le_succ_of_le hi),
      h n (Nat.le_succ _),h (n+1) le_rfl]

theorem density_replace (n : ℕ) (σ : SpinConfiguration N) (x : D.Row) :
    D.density (n+1) (D.replace (n+1) σ x) =
      D.density n σ * D.transition (D.row n σ,x) := by
  rw [density_succ,row_replace_self,D.row_replace (Nat.ne_of_lt (Nat.lt_succ_self n))]
  exact congrArg (· * _) (D.density_congr fun i hi =>
    D.row_replace (Nat.ne_of_lt (Nat.lt_succ_of_le hi)) _ _)

theorem integrate_last (n : ℕ) (F : C(SpinConfiguration N,ℝ))
    (hF : ∀ σ x, F (D.replace (n+1) σ x) = F σ) (H : C(D.Row × D.Row,ℝ)) :
    (∫ σ, F σ * H (D.row n σ,D.row (n+1) σ) * D.density (n+1) σ ∂D.ρ.toMeasure) =
      ∫ σ, F σ * D.advance H (D.row n σ) * D.density n σ ∂D.ρ.toMeasure := by
  have hc : Continuous fun σ => F σ * H (D.row n σ,D.row (n+1) σ) * D.density (n+1) σ :=
    (F.continuous.mul (H.continuous.comp ((D.continuous_row n).prodMk
      (D.continuous_row (n+1))))).mul (D.density _).continuous
  refine (D.integral_replace (n+1) ⟨_,hc⟩).trans ?_
  apply integral_congr_ae
  filter_upwards with σ
  rw [advance_apply,← integral_const_mul,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  simp only [ContinuousMap.coe_mk,hF,density_replace,row_replace_self,
    D.row_replace (Nat.ne_of_lt (Nat.lt_succ_self n))]
  ring

theorem discard_last (n : ℕ) (F : C(SpinConfiguration N,ℝ))
    (hF : ∀ σ x, F (D.replace (n+1) σ x) = F σ) :
    (∫ σ, F σ * D.density (n+1) σ ∂D.ρ.toMeasure) =
      ∫ σ, F σ * D.density n σ ∂D.ρ.toMeasure := by
  simpa only [ContinuousMap.one_apply,mul_one,advance_apply,one_mul,integral_transition] using
    D.integrate_last n F hF 1

theorem discard_tail {m n : ℕ} (hmn : m ≤ n) (F : C(SpinConfiguration N,ℝ))
    (hF : ∀ i, m < i → ∀ σ x, F (D.replace i σ x) = F σ) :
    (∫ σ, F σ * D.density n σ ∂D.ρ.toMeasure) =
      ∫ σ, F σ * D.density m σ ∂D.ρ.toMeasure := by
  induction n,hmn using Nat.le_induction with
  | base => rfl
  | succ i hi ih => exact (D.discard_last i F (hF _ (Nat.lt_succ_of_le hi))).trans ih

end Stack

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
