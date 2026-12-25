module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Stable.Half

/-! Continuity of the quadratic form of item 9 of decay-vanish.md, section four, in its
coefficients, and a bound at equal variables for all numbers of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N} {L m : ℕ}
  {p : Space} {q : Fin m → Space} {r ε : ℝ}

theorem Tame.sum {A E : Type*} [NormedAddCommGroup E] (S : Finset A) {f : A → ℝ × ℕ → E}
    (h : ∀ a ∈ S, Tame (f a)) : Tame fun x => ∑ a ∈ S, f a x :=
  (Asymptotics.IsBigO.sum h).congr_left fun x => Finset.sum_apply x S f

theorem real_tame (c : ℝ) : Tame fun _ : ℝ × ℕ => c := Tame.of_small tendsto_const_nhds

theorem coefficient_inv (hp : Positive i j ν) : Tame fun x => (coefficient i j ν x.2)⁻¹ := by
  obtain ⟨a,b,ha,h⟩ := hp
  refine Asymptotics.IsBigO.of_bound a⁻¹ ((near_snd.eventually h).mono fun x hx => ?_)
  rw [norm_one,mul_one,norm_inv,Real.norm_eq_abs,abs_of_pos (ha.trans_le hx.1)]
  exact inv_anti₀ ha hx.1

/-- The form is continuous in its coefficients. -/
theorem quad_close (hp : Positive i j ν) {E E' K K' : Fin m → ℝ × ℕ → ℝ}
    {B B' : Fin m → Fin m → ℝ × ℕ → ℝ} (hE : ∀ k, Tendsto (fun x => E k x - E' k x) near (𝓝 0))
    (hK : ∀ k, Tendsto (fun x => K k x - K' k x) near (𝓝 0))
    (hB : ∀ k l, k < l → Tendsto (fun x => B k l x - B' k l x) near (𝓝 0)) (x₀ : ℝ)
    (ω : Fin m → ℝ) :
    Tendsto (fun x => quad (coefficient i j ν x.2) (fun k => E k x) (fun k => K k x)
      (fun k l => B k l x) x₀ ω - quad (coefficient i j ν x.2) (fun k => E' k x) (fun k => K' k x)
        (fun k l => B' k l x) x₀ ω) near (𝓝 0) := by
  have hi := coefficient_inv hp
  have h1 := tendsto_finsetSum Finset.univ fun k _ =>
    small_mul (hE k) (hi.mul (real_tame (x₀ * ω k)))
  have h2 := tendsto_finsetSum Finset.univ fun k _ =>
    small_mul (hK k) (hi.mul (real_tame (ω k ^ 2)))
  have h3 := tendsto_finsetSum Finset.univ fun k _ => tendsto_finsetSum Finset.univ fun l _ =>
    show Tendsto (fun x => if k < l then (B k l x - B' k l x) *
      ((coefficient i j ν x.2)⁻¹ * (coefficient i j ν x.2)⁻¹ * (ω k * ω l)) else 0) near (𝓝 0) by
      split_ifs with hkl
      · exact small_mul (hB k l hkl) ((hi.mul hi).mul (real_tame _))
      · exact tendsto_const_nhds
  have h4 := (h1.add h2).add h3
  simp only [Finset.sum_const_zero,add_zero] at h4
  refine h4.congr fun x => ?_
  have h5 : (∑ k, ∑ l, if k < l then (B k l x - B' k l x) *
      ((coefficient i j ν x.2)⁻¹ * (coefficient i j ν x.2)⁻¹ * (ω k * ω l)) else 0) =
        (∑ k, ∑ l, if k < l then B k l x / coefficient i j ν x.2 ^ 2 * (ω k * ω l) else 0) -
          ∑ k, ∑ l, if k < l then B' k l x / coefficient i j ν x.2 ^ 2 * (ω k * ω l) else 0 := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · ring
    · ring
  have h6 (a a' b : Fin m → ℝ) : (∑ k, (a k - a' k) * ((coefficient i j ν x.2)⁻¹ * b k)) =
      (∑ k, a k / coefficient i j ν x.2 * b k) - ∑ k, a' k / coefficient i j ν x.2 * b k := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h5,h6 (fun k => E k x),h6 (fun k => K k x)]
  simp only [quad,polar]
  ring

/-- The form at equal variables is bounded for all numbers of labels. -/
theorem quad_one {α c : ℝ} (hα : 0 < α) (hc : 1 / 2 ≤ c) (hc' : c ≤ 1) (E K : Fin m → ℝ)
    (B : Fin m → Fin m → ℝ) : quad (c * α) E K B 1 (fun _ => 1) ≤
      α + 2 * |∑ k, E k * α⁻¹| + 2 * |∑ k, K k * α⁻¹| +
        4 * |∑ k, ∑ l, if k < l then B k l * (α⁻¹ * α⁻¹) else 0| := by
  have hc0 : 0 < c := by linarith
  have h1 : c⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hc0 two_pos]
    linarith
  have h2 (e : Fin m → ℝ) : (∑ k, e k / (c * α) * (1 * 1)) = c⁻¹ * ∑ k, e k * α⁻¹ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by field_simp
  have h3 : (∑ k, ∑ l, if k < l then B k l / (c * α) ^ 2 * (1 * 1) else 0) =
      c⁻¹ ^ 2 * ∑ k, ∑ l, if k < l then B k l * (α⁻¹ * α⁻¹) else 0 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · field_simp
    · ring
  have h4 (t : ℝ) : c⁻¹ * t ≤ 2 * |t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self t) (inv_nonneg.mpr hc0.le)).trans
      (mul_le_mul_of_nonneg_right h1 (abs_nonneg t))
  have h5 (t : ℝ) : c⁻¹ ^ 2 * t ≤ 4 * |t| := by
    have h6 : c⁻¹ ^ 2 ≤ 4 := by nlinarith [inv_nonneg.mpr hc0.le]
    exact (mul_le_mul_of_nonneg_left (le_abs_self t) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right h6 (abs_nonneg t))
  have h7 : quad (c * α) E K B 1 (fun _ => 1) = c * α + c⁻¹ * (∑ k, E k * α⁻¹) +
      c⁻¹ * (∑ k, K k * α⁻¹) +
        c⁻¹ ^ 2 * ∑ k, ∑ l, if k < l then B k l * (α⁻¹ * α⁻¹) else 0 := by
    rw [quad,polar,← h2,← h2,← h3]
    simp only [one_pow,mul_one]
  rw [h7]
  have h8 : c * α ≤ α := mul_le_of_le_one_left hα.le hc'
  linarith [h4 (∑ k, E k * α⁻¹),h4 (∑ k, K k * α⁻¹),
    h5 (∑ k, ∑ l, if k < l then B k l * (α⁻¹ * α⁻¹) else 0)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
