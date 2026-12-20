module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryExpand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Cluster

/-! At fixed open edges the relative spin must be constant on each
component. All such colourings have the same total weight.
See continuity/scalar-variance/finite.md, lines 34–57. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ} {β : ℝ}

def K (β : ℝ) (o : Bits l) (σ τ : BoxConfig l) : ℝ :=
  ∏ e : ↥(bonds l), if o e then
    Real.exp (β * (monomial (term l e.val) σ + monomial (term l e.val) τ)) - 1
  else 1

def constant (o : Bits l) (η : BoxConfig l) : Prop :=
  ∀ e : ↥(bonds l), o e = true → monomial (term l e.val) η = 1

theorem K_mul (β : ℝ) (o : Bits l) (σ η : BoxConfig l) :
    K β o σ (multiplySpins σ η) = if constant o η then K β o σ σ else 0 := by
  by_cases h : constant o η
  · rw [ite_eq_left h, K, K]
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases he : o e = true
    · rw [monomial_multiply, h e he, mul_one]
    · rw [ite_eq_right he, ite_eq_right he]
  · rw [ite_eq_right h, K]
    unfold constant at h
    push Not at h
    obtain ⟨e,he,hn⟩ := h
    have hm := ((abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp
      (monomial_abs (term l e.val) η)).resolve_left hn
    refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
    rw [ite_eq_left he, monomial_multiply, hm, mul_neg_one, add_neg_cancel, mul_zero,
      Real.exp_zero, sub_self]

def tone (β : ℝ) (o : Bits l) (p : Index l) (η : BoxConfig l) : ℝ :=
  ∑ σ : BoxConfig l, monomial p σ * K β o σ (multiplySpins σ η)

theorem tone_eq (β : ℝ) (o : Bits l) (p : Index l) (η : BoxConfig l) :
    tone β o p η = if constant o η then
      ∑ σ : BoxConfig l, monomial p σ * K β o σ σ else 0 := by
  by_cases h : constant o η <;> simp [tone, K_mul, h]

theorem tone_sum (β : ℝ) (o : Bits l) (p : Index l) :
    (∑ η, tone β o p η) = H β l p o *
      ((Fintype.card (BoxConfig l):ℝ)^2 * Real.cosh β ^ (2 * (bonds l).card)) := by
  unfold tone
  rw [H_expand, Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Fintype.sum_bijective (multiplySpins σ)
    (multiplySpins_involutive σ).bijective _ _ fun _ => rfl

theorem tone_nonneg (hb : 0 ≤ β) (o : Bits l) (p : Index l) (η : BoxConfig l) :
    0 ≤ tone β o p η := by
  rw [tone_eq]
  split
  next he =>
    have hc : 0 < ((Finset.univ.filter (constant o)).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩)
    have hn : 0 ≤ ∑ τ, tone β o p τ := by
      rw [tone_sum]
      exact mul_nonneg (H_nonneg hb _ _) (mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.cosh_pos β).le _))
    simp_rw [tone_eq] at hn
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hn
    exact nonneg_of_mul_nonneg_right hn hc
  next => exact le_rfl

theorem sum_K (β : ℝ) (σ τ : BoxConfig l) :
    (∑ o : Bits l, K β o σ τ) =
      boltzmann (bonds l) (term l) (fun _ => β) σ *
        boltzmann (bonds l) (term l) (fun _ => β) τ := by
  let f (e : ↥(bonds l)) (b : Bool) := if b then
    Real.exp (β * (monomial (term l e.val) σ + monomial (term l e.val) τ)) - 1 else 1
  rw [show (∑ o : Bits l, K β o σ τ) = ∏ e, ∑ b, f e b from (Fintype.prod_sum f).symm]
  rw [boltzmann, boltzmann, ← Real.exp_add, ← Finset.sum_add_distrib,
    ← Finset.sum_coe_sort (bonds l) (fun e => β * monomial (term l e) σ +
      β * monomial (term l e) τ), Real.exp_sum]
  exact Finset.prod_congr rfl fun e _ => by simp [f, mul_add]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
end
