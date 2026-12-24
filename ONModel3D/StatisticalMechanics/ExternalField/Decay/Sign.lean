module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Signed

/-! Signs of the free component. For fixed absolute values they form an Ising
ferromagnet without a field, so the two-point function stays nonnegative after
multiplication by a nonnegative reading of the other data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

open MeasureTheory LeeYang
open LayerBridge.Capacity (exchange)
open FixedCenter.Large.Sign renaming unit → value
open FixedCenter.Large.Sign (flip flip_hidden flip_other average integral_average blind_average
  integral_flip)
open FixedCenter.Large.Radial (toUnit unit_toUnit monomial_single)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign numerator numerator_nonneg
  boltzmann monomial_add)
open scoped InnerProductSpace

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a : Fin N}
  {u v : E → I} {J : E → ℝ} {w A : I → Fin N → ℝ}

/-- The first Griffiths inequality for two spins without a field. -/
theorem sum_pair_nonneg (u v : E → I) {B : E → ℝ} (hB : ∀ e, 0 ≤ B e) (l m : I) :
    0 ≤ ∑ ε : I → ℤˣ, value (ε l) * value (ε m) *
      Real.exp (∑ e, B e * (value (ε (u e)) * value (ε (v e)))) := by
  have h := numerator_nonneg (Finset.univ : Finset E)
    (fun e => Pi.single (u e) 1 + Pi.single (v e) 1) B (fun e _ => hB e)
    (Pi.single l 1 + Pi.single m 1)
  refine h.trans_eq ?_
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => toUnit) _ _ fun ξ => ?_
  have hu (i : I) : value ((Equiv.piCongrRight fun _ => toUnit) ξ i) = sign (ξ i) := unit_toUnit _
  rw [boltzmann, mul_comm]
  simp only [hu, monomial_single, monomial_add]

omit [DecidableEq I] in
/-- The action with changed signs of the free component. -/
theorem graphAction_flip (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (ε : I → ℤˣ)
    (σ : I → Spin N) : graphAction u v J w A (flip a ε σ) =
    (graphAction u v J w A σ - ∑ e, J e * ((σ (u e)).val a * (σ (v e)).val a)) +
      ∑ e, J e * ((σ (u e)).val a * (σ (v e)).val a) * (value (ε (u e)) * value (ε (v e))) := by
  have hi (x y : SpinSpace N) : ⟪x, y⟫_ℝ = ∑ k, x k * y k := by
    simp [PiLp.inner_apply, mul_comm]
  have he (e : E) : ⟪(flip a ε σ (u e)).val, (flip a ε σ (v e)).val⟫_ℝ =
      ⟪(σ (u e)).val, (σ (v e)).val⟫_ℝ - (σ (u e)).val a * (σ (v e)).val a +
        (σ (u e)).val a * (σ (v e)).val a * (value (ε (u e)) * value (ε (v e))) := by
    rw [hi, hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
      ← Finset.add_sum_erase (s := Finset.univ) (a := a)
        (fun k => (σ (u e)).val k * (σ (v e)).val k) (Finset.mem_univ a), flip_hidden, flip_hidden]
    rw [Finset.sum_congr rfl fun k hk => by
      rw [flip_other _ _ _ (Finset.ne_of_mem_erase hk),
        flip_other _ _ _ (Finset.ne_of_mem_erase hk)]]
    ring
  have hs (i : I) (j : Fin N) : w i j * (flip a ε σ i).val j - A i j * ((flip a ε σ i).val j)^2 =
      w i j * (σ i).val j - A i j * ((σ i).val j)^2 := by
    by_cases hj : j = a
    · subst hj
      simp [hw, ha]
    · rw [flip_other _ _ _ hj]
  simp only [graphAction, exchange, he, hs]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  ring

theorem integral_pair_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0)
    (l m : I) {φ : (I → Spin N) → ℝ} (hφ : Continuous φ) (hb : ∀ ε σ, φ (flip a ε σ) = φ σ)
    (hp : ∀ σ, 0 ≤ φ σ) :
    0 ≤ ∫ σ, φ σ * ((σ l).val a * (σ m).val a) * Real.exp (graphAction u v J w A σ)
      ∂prior I N := by
  let S := graphAction (N := N) u v J w A
  let G (σ : I → Spin N) := φ σ * ((σ l).val a * (σ m).val a) * Real.exp (S σ)
  have hc : Continuous G := (hφ.mul ((continuous_coord l a).mul (continuous_coord m a))).mul
    (continuous_graphAction u v J w A).rexp
  change 0 ≤ ∫ σ, G σ ∂prior I N
  rw [← integral_average (a := a) hc]
  refine integral_nonneg fun σ => ?_
  let δ : I → ℤˣ := fun i => if 0 ≤ (σ i).val a then 1 else -1
  have hδ (i : I) : 0 ≤ (flip a δ σ i).val a := by
    rw [flip_hidden]
    by_cases hi : 0 ≤ (σ i).val a
    · simp [δ, hi, value]
    · have := (not_le.mp hi).le
      simp [δ, hi, value, this]
  rw [← blind_average (a := a) G δ σ]
  let τ := flip a δ σ
  change 0 ≤ average a _ τ
  refine mul_nonneg (inv_nonneg.mpr FixedCenter.Large.Sign.card_pos.le) ?_
  let R := S τ - ∑ e, J e * ((τ (u e)).val a * (τ (v e)).val a)
  have he (ε : I → ℤˣ) : G (flip a ε τ) =
      (φ τ * ((τ l).val a * (τ m).val a) * Real.exp R) *
        (value (ε l) * value (ε m) * Real.exp (∑ e, J e * ((τ (u e)).val a * (τ (v e)).val a) *
          (value (ε (u e)) * value (ε (v e))))) := by
    simp only [G, S, R, hb, flip_hidden]
    rw [graphAction_flip hw ha, Real.exp_add]
    ring
  simp only [he, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (mul_nonneg (hp τ) (mul_nonneg (hδ l) (hδ m))) (Real.exp_pos _).le)
    (sum_pair_nonneg u v (fun e => mul_nonneg (hJ e) (mul_nonneg (hδ _) (hδ _))) l m)

theorem mean_pair_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0)
    (l m : I) {φ : (I → Spin N) → ℝ} (hφ : Continuous φ) (hb : ∀ ε σ, φ (flip a ε σ) = φ σ)
    (hp : ∀ σ, 0 ≤ φ σ) :
    0 ≤ mean (graphAction u v J w A) (fun σ => φ σ * ((σ l).val a * (σ m).val a)) :=
  div_nonneg (integral_pair_nonneg hJ hw ha l m hφ hb hp)
    (LeeYang.partition_pos (continuous_graphAction u v J w A)).le

omit [DecidableEq I] in
/-- The free component has mean zero. -/
theorem mean_axis (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (l : I) :
    mean (graphAction u v J w A) (fun σ => (σ l).val a) = 0 := by
  have h := integral_flip (a := a) (fun _ : I => -1)
    fun σ => (σ l).val a * Real.exp (graphAction u v J w A σ)
  have hu : value (-1) = -1 := by simp [value]
  simp only [flip_hidden, graphAction_flip hw ha, hu, neg_mul, one_mul, mul_neg, neg_neg, mul_one,
    sub_add_cancel, integral_neg] at h
  rw [mean, show (∫ σ, (σ l).val a * Real.exp (graphAction u v J w A σ) ∂prior I N) = 0 by
    linarith, zero_div]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
