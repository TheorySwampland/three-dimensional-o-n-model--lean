module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Sign.Average
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Projection.Action
public import NonzeroQFT.Griffiths

/-! A reading odd in the sign of one coordinate along the field and even in all
other signs has a nonnegative mean when it has the sign of that coordinate,
uniform-phase-diagram/arm/radial.md, lines 114–120. For fixed absolute values
the signs form an Ising ferromagnet in a nonnegative field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial

open MeasureTheory LeeYang PhaseDiagram
open Projection (Poly ev act ev_act continuous_ev)
open Sign (flip unit unit_eq unit_mul flip_hidden flip_other flip_flip average average_nonneg
  integral_average blind_average)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FiniteSpin.monomial)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign numerator numerator_nonneg boltzmann
  monomial_add)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

/-- The sign of a truth value. -/
def toUnit : Bool ≃ ℤˣ where
  toFun b := if b then 1 else -1
  invFun t := decide (t = 1)
  left_inv b := by cases b <;> decide
  right_inv t := by
    rcases Int.units_eq_one_or t with rfl | rfl <;> decide

theorem unit_toUnit (b : Bool) : unit (toUnit b) = sign b := by
  cases b <;> simp [toUnit, unit, sign]

theorem monomial_single (i : I) (ξ : I → Bool) : FiniteSpin.monomial (Pi.single i 1) ξ = sign (ξ i) := by
  rw [FiniteSpin.monomial, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The first Griffiths inequality for one spin. -/
theorem sum_sign_nonneg {A : E → ℝ} {g : I → ℝ} (hA : ∀ e, 0 ≤ A e) (hg : ∀ i, 0 ≤ g i) (l : I) :
    0 ≤ ∑ ε : I → ℤˣ, unit (ε l) * Real.exp (∑ e, A e * (unit (ε (u e)) * unit (ε (v e))) +
      ∑ i, g i * unit (ε i)) := by
  let term : E ⊕ I → I → ℕ := Sum.elim (fun e => Pi.single (u e) 1 + Pi.single (v e) 1)
    fun i => Pi.single i 1
  have h := numerator_nonneg (Finset.univ : Finset (E ⊕ I)) term (Sum.elim A g)
    (fun k _ => by
      rcases k with e | i
      · exact hA e
      · exact hg i) (Pi.single l 1)
  refine h.trans_eq ?_
  refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => toUnit) _ _ fun ξ => ?_
  have hu (i : I) : unit ((Equiv.piCongrRight fun _ => toUnit) ξ i) = sign (ξ i) := unit_toUnit _
  rw [boltzmann, mul_comm]
  simp only [hu, monomial_single, Fintype.sum_sum_type, term, Sum.elim_inl, Sum.elim_inr,
    monomial_add]

omit [DecidableEq I] in
/-- The action with changed signs. -/
theorem ev_flip (ε : I → ℤˣ) (σ : I → Spin N) : ev (act a u v J h 0) (flip a ε σ) =
    ∑ e, J e * ∑ k ∈ Finset.univ.erase a, (σ (u e)).val k * (σ (v e)).val k +
      (∑ e, J e * ((σ (u e)).val a * (σ (v e)).val a) * (unit (ε (u e)) * unit (ε (v e))) +
        ∑ i, h i * (σ i).val a * unit (ε i)) := by
  have he (e : E) : ∑ k, (flip a ε σ (u e)).val k * (flip a ε σ (v e)).val k =
      (σ (u e)).val a * (σ (v e)).val a * (unit (ε (u e)) * unit (ε (v e))) +
        ∑ k ∈ Finset.univ.erase a, (σ (u e)).val k * (σ (v e)).val k := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), flip_hidden, flip_hidden]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun k hk => by
        rw [flip_other _ _ _ (Finset.ne_of_mem_erase hk), flip_other _ _ _ (Finset.ne_of_mem_erase hk)]
  simp only [act, Projection.ev_add, Projection.ev_sum, Projection.ev_mul, Projection.ev_C,
    Projection.ev_X, add_zero, he, flip_hidden]
  simp only [mul_add, Finset.sum_add_distrib]
  rw [add_comm (∑ e, J e * ((σ (u e)).val a * (σ (v e)).val a * _)), add_assoc]
  congr 1
  congr 1
  · exact Finset.sum_congr rfl fun e _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

theorem integral_signed_nonneg (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) (l : I)
    {T : (I → Spin N) → ℝ} (hT : Continuous T)
    (hs : ∀ ε σ, T (flip a ε σ) = unit (ε l) * T σ) (hp : ∀ σ, 0 ≤ (σ l).val a → 0 ≤ T σ) :
    0 ≤ ∫ σ, T σ * Real.exp (ev (act a u v J h 0) σ) ∂prior I N := by
  let S := act a u v J h (0 : Poly I N)
  have hc : Continuous fun σ => T σ * Real.exp (ev S σ) := hT.mul (continuous_ev S).rexp
  rw [← integral_average (a := a) hc]
  refine integral_nonneg fun σ => ?_
  let δ : I → ℤˣ := fun i => if 0 ≤ (σ i).val a then 1 else -1
  have hδ (i : I) : 0 ≤ (flip a δ σ i).val a := by
    rw [flip_hidden]
    by_cases hi : 0 ≤ (σ i).val a
    · simp [δ, hi, unit]
    · have := (not_le.mp hi).le
      simp [δ, hi, unit, this]
  rw [← blind_average (a := a) (fun σ => T σ * Real.exp (ev S σ)) δ σ]
  let τ := flip a δ σ
  change 0 ≤ average a _ τ
  refine mul_nonneg (inv_nonneg.mpr Sign.card_pos.le) ?_
  have he (ε : I → ℤˣ) : T (flip a ε τ) * Real.exp (ev S (flip a ε τ)) =
      (T τ * Real.exp (∑ e, J e * ∑ k ∈ Finset.univ.erase a, (τ (u e)).val k * (τ (v e)).val k)) *
        (unit (ε l) * Real.exp (∑ e, J e * ((τ (u e)).val a * (τ (v e)).val a) *
          (unit (ε (u e)) * unit (ε (v e))) + ∑ i, h i * (τ i).val a * unit (ε i))) := by
    rw [hs, ev_flip, Real.exp_add]
    ring
  simp only [he, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg (hp τ (hδ l)) (Real.exp_pos _).le)
    (sum_sign_nonneg (fun e => mul_nonneg (hJ e) (mul_nonneg (hδ _) (hδ _)))
      (fun i => mul_nonneg (hh i) (hδ i)) l)


end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial
end
