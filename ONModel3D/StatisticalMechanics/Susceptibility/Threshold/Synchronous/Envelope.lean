module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Mixed

/-! Sum the positive and negative orientations separately under the
same product envelope. The distinguished character records the sites
already inserted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Wick

open MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm

variable {β : ℝ} {I J : Type} [Fintype I] [Fintype J] (x : I → Site) (u : I → ℝ)

def edge (x : I → Site) (p : I × I) : XY.Charge Site :=
  XY.evaluation (x p.1) / XY.evaluation (x p.2)

def envelope (β : ℝ) (x : I → Site) (u : I → ℝ) (n : ℕ) (r : XY.Charge Site) : ℝ :=
  ∑ P : Fin n → I, ∑ N : Fin n → I, weight u P * weight u N *
    readCharge (XY.freeState β) (r * (leg x P / leg x N)) ^ 2

theorem envelope_nonneg (hu : ∀ i, 0 ≤ u i) (n : ℕ) (r : XY.Charge Site) :
    0 ≤ envelope β x u n r :=
  Finset.sum_nonneg fun P _ => Finset.sum_nonneg fun N _ => mul_nonneg
    (mul_nonneg (weight_nonneg _ hu P) (weight_nonneg _ hu N)) (sq_nonneg _)

theorem envelope_zero (β : ℝ) (r : XY.Charge Site) :
    envelope β x u 0 r = readCharge (XY.freeState β) r ^ 2 := by
  simp [envelope,weight,leg]

theorem envelope_one (β : ℝ) (n : ℕ) : envelope β x u n 1 = total β x u n := by
  simp only [envelope,one_mul,total,term,value]

theorem envelope_succ (β : ℝ) (n : ℕ) (r : XY.Charge Site) :
    envelope β x u (n+1) r =
      ∑ i, ∑ j, u i * u j * envelope β x u n (r * edge x (i,j)) := by
  let T (P N : Fin (n+1) → I) :=
    weight u P * weight u N * readCharge (XY.freeState β) (r * (leg x P / leg x N)) ^ 2
  let e := Fin.consEquiv (fun _ : Fin (n+1) => I)
  have he (i j : I) (P N : Fin n → I) :
      T (e (i,P)) (e (j,N)) =
        u i * u j * (weight u P * weight u N *
          readCharge (XY.freeState β) (r * edge x (i,j) * (leg x P / leg x N)) ^ 2) := by
    have hl (i : I) (P : Fin n → I) :
        leg x (e (i,P)) = XY.evaluation (x i) * leg x P := by
      rw [leg_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Function.comp_def,Fin.cons_succ]
    have hw (i : I) (P : Fin n → I) : weight u (e (i,P)) = u i * weight u P := by
      unfold weight
      rw [Fin.prod_univ_succ]
      simp only [e,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    unfold T
    rw [hl,hl,hw,hw,mul_div_mul_comm,← mul_assoc r]
    unfold edge
    ring
  change (∑ P, ∑ N, T P N) = _
  rw [← e.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi (P : Fin n → I) :
      (∑ N, T (e (i,P)) N) = ∑ j, ∑ N, T (e (i,P)) (e (j,N)) := by
    rw [← e.sum_comp,Fintype.sum_prod_type]
  simp_rw [hi]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [he,envelope,Finset.mul_sum]

theorem orient (hu : ∀ i, 0 ≤ u i) (n : ℕ) (r : XY.Charge Site)
    {p : J → I × I} (hp : Function.Injective p) {a : J → ℝ}
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) :
    (∑ j, |a j| * envelope β x u n (r * edge x (p j))) ≤ envelope β x u (n+1) r := by
  classical
  rw [envelope_succ]
  let T (t : I × I) := u t.1 * u t.2 * envelope β x u n (r * edge x t)
  change _ ≤ ∑ i, ∑ j, T (i,j)
  rw [← Fintype.sum_prod_type]
  exact Finset.sum_le_sum_of_injOn p (fun _ _ _ _ he => hp he) (fun _ _ => Finset.mem_univ _)
    (fun j _ => mul_le_mul_of_nonneg_right (ha j) (envelope_nonneg x u hu _ _))
    (fun t _ _ => mul_nonneg (mul_nonneg (hu t.1) (hu t.2)) (envelope_nonneg x u hu _ _))

theorem both (hu : ∀ i, 0 ≤ u i) (n : ℕ) (r : XY.Charge Site)
    {p : J → I × I} (hp : Function.Injective p) {a : J → ℝ}
    (ha : ∀ j, |a j| ≤ u (p j).1 * u (p j).2) :
    (∑ j, |a j| * ((envelope β x u n (r * edge x (p j)) +
      envelope β x u n (r / edge x (p j))) / 2)) ≤ envelope β x u (n+1) r := by
  have h₁ := orient (β := β) x u hu n r hp ha
  have h₂ := orient (β := β) (a := a) x u hu n r (Prod.swap_injective.comp hp)
    (fun j => (ha j).trans_eq (mul_comm _ _))
  have hs (j : J) : r * edge x ((Prod.swap ∘ p) j) = r / edge x (p j) := by
    rw [div_eq_mul_inv r,edge,edge,inv_div]
    rfl
  simp only [hs] at h₂
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib]
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Synchronous.Wick
end
