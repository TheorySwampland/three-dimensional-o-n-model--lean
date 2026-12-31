module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Extract
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance.Increment

/-! Uniform finite-graph estimate for every fixed choice of local arrows.
The graph may vary, and the outside charge can depend on the graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance

open PhaseDiagram PhaseDiagram.XY
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
open XY.Current (direction monomial rate Arrow)

variable {I E J : Type} [Fintype J] {β δ : ℝ}

def price (β δ : ℝ) (m : Arrow J → ℕ) : ℝ :=
  let s := Fintype.card J * β
  (1 + Real.exp s * width δ * s * Real.exp s ^ 2) /
    Current.weight (rate fun _ : J => width δ * β) m

private theorem weight_pos (hb : 0 < β) (hδ : 0 < δ) (m : Arrow J → ℕ) :
    0 < Current.weight (rate fun _ : J => width δ * β) m := by
  have hw := width_pos hδ
  unfold Current.weight rate
  exact Finset.prod_pos fun _ _ => by positivity

theorem price_pos (hb : 0 < β) (hδ : 0 < δ) (m : Arrow J → ℕ) :
    0 < price β δ m := by
  have hw := width_pos hδ
  exact div_pos (add_pos_of_pos_of_nonneg one_pos (by positivity)) (weight_pos hb hδ m)

variable [Fintype I] [Fintype E]

theorem finite (q : E → Charge I) {A : E → ℝ} (ha : ∀ e, 0 ≤ A e)
    (j : J ↪ E) (hj : ∀ i, β ≤ A (j i))
    (hb : 0 < β) (hδ : 0 < δ) (hδ' : δ < 1)
    (p : Charge I) (m : Arrow J → ℕ) :
    mark (XY.fourier q A) p (monomial (direction (q ∘ j)) m) ≤
      price β δ m * (∑ i, mark (XY.fourier q A) p (q (j i))) ^ (1-δ) := by
  classical
  let U := Finset.univ.map j
  let d : E → ℝ := fun e => if e ∈ U then β else 0
  have hd (e : E) : 0 ≤ d e := by unfold d; split <;> positivity
  have hdj (i : J) : d (j i) = β := ite_eq_left (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have hd' (e : E) : d e ≤ A e := by
    by_cases he : e ∈ U
    · obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp he
      rw [hdj]
      exact hj _
    · rw [show d e = 0 from ite_eq_right he]
      exact ha _
  have hsum (F : E → ℝ) : (∑ e, d e * F e) = ∑ i, β * F (j i) := by
    rw [← Finset.sum_subset (Finset.subset_univ U)
      (f := fun e => d e * F e) (fun e _ he => by rw [show d e = 0 from ite_eq_right he,zero_mul])]
    simp only [U,Finset.sum_map,hdj]
  let s : ℝ := Fintype.card J * β
  have hs : ∑ e, d e = s := by simpa [s] using hsum (fun _ => 1)
  let D := ∑ i, mark (XY.fourier q A) p (q (j i))
  have hn (i : J) := mark_nonneg q ha p (q (j i))
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ => hn i
  have hu (e : E) (he : d e ≠ 0) : mark (XY.fourier q A) p (q e) ≤ D := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp
      (show e ∈ U from Classical.byContradiction fun h => he (ite_eq_right h))
    exact Finset.single_le_sum (fun i _ => hn i) hi
  let B := A + width δ • d
  let b := fun _ : J => width δ * β
  have he (x : I → Circle) : angleWeight q A 1 x * angleWeight (q ∘ j) b 1 x =
      angleWeight q B 1 x := by
    simp only [B,b,angleWeight,Pi.one_apply,mul_one,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul,Function.comp_apply,← Real.exp_add,add_mul,Finset.sum_add_distrib,
      mul_assoc (width δ),← Finset.mul_sum,hsum]
  have hw := width_pos hδ
  have hl := extract q p (q ∘ j) ha (fun _ => (mul_pos hw hb).le) he m
  have hx := increment q hd' hd hδ hδ' p hu
  have hz := partition_raise q A hd hδ hδ'
  rw [hs] at hx hz
  have hK : 0 ≤ width δ * (s * (Real.exp s ^ 2 * D ^ (1-δ))) :=
    mul_nonneg hw.le (mul_nonneg (Finset.sum_nonneg (fun i _ => hd i) |>.trans_eq hs)
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hD _)))
  have ht := hl.trans (mul_le_mul_of_nonneg_left hx
    (div_nonneg (XY.partition_pos ..).le (XY.partition_pos ..).le) |>.trans
      (mul_le_mul_of_nonneg_right hz hK))
  apply le_of_mul_le_mul_left _ (weight_pos hb hδ m)
  refine ht.trans ?_
  change Real.exp s * (width δ * (s * (Real.exp s ^ 2 * D ^ (1-δ)))) ≤
    Current.weight (rate b) m *
      ((1 + Real.exp s * width δ * s * Real.exp s ^ 2) / Current.weight (rate b) m * D ^ (1-δ))
  rw [← mul_assoc (Current.weight _ _),mul_div_cancel₀ _ (weight_pos hb hδ m).ne']
  linarith only [Real.rpow_nonneg hD (1-δ)]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Enhance
end
