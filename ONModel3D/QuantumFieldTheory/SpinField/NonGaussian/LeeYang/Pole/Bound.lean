module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole.Coefficient

/-! A positive-residue directional derivative is controlled by the square root of the fourth reciprocal-root sum of the unperturbed line. No lower bound on its first coefficient is used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole

open Polynomial Filter
open scoped Topology
variable {p q u v : ℝ[X]} {a b : ℝ} {m n : ℕ}

def Bounded (p q : ℕ → ℝ) := third p q ≤ Real.sqrt (powerSum p 3) * first p q

theorem continuous_first : Continuous fun x : (ℕ → ℝ) × (ℕ → ℝ) => first x.1 x.2 := by
  unfold first
  fun_prop

theorem continuous_third : Continuous fun x : (ℕ → ℝ) × (ℕ → ℝ) => third x.1 x.2 := by
  unfold third
  fun_prop

theorem pass {ι : Type*} {l : Filter ι} [NeBot l] {f g : ι → ℕ → ℝ} {F G : ℕ → ℝ}
    (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) (h : ∀ᶠ i in l, Bounded (f i) (g i)) :
    Bounded F G :=
  le_of_tendsto_of_tendsto (continuous_third.continuousAt.tendsto.comp (hf.prodMk_nhds hg))
    (((continuous_powerSum 3).continuousAt.tendsto.comp hf).sqrt.mul
      (continuous_first.continuousAt.tendsto.comp (hf.prodMk_nhds hg))) h

theorem Resolves.bound (h : Resolves p q) (hs : p.Splits) (h₀ : p.eval 0 = 1) :
    Bounded p.coeff q.coeff := by
  obtain ⟨d,hd,rfl⟩ := h
  let S := p.roots.toFinset
  have h₁ : first p.coeff (∑ a ∈ S, C (d a) * blade p a).coeff =
      ∑ a ∈ S, d a * first p.coeff (blade p a).coeff := by
    simp only [first,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have h₃ : third p.coeff (∑ a ∈ S, C (d a) * blade p a).coeff =
      ∑ a ∈ S, d a * third p.coeff (blade p a).coeff := by
    simp only [third,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  change third _ (∑ a ∈ S, C (d a) * blade p a).coeff ≤ _ * first _ (∑ a ∈ S, C (d a) * blade p a).coeff
  rw [h₁,h₃,Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  have he := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hpow : a⁻¹^2 ≤ Real.sqrt (powerSum p.coeff 3) := by
    rw [← Real.sqrt_sq (sq_nonneg a⁻¹),← pow_mul]
    exact Real.sqrt_le_sqrt (root_bound hs h₀ he)
  rw [(blade_read h₀ he).1,(blade_read h₀ he).2,mul_left_comm _ (d a)]
  exact mul_le_mul_of_nonneg_left
    ((by ring : a⁻¹^4 = a⁻¹^2 * a⁻¹^2).le.trans
      (mul_le_mul_of_nonneg_right hpow (sq_nonneg _))) (hd a ha)

theorem Resolves.scale (h : Resolves p q) {r : ℝ} (hr : r ≠ 0) :
    Resolves (C r*p) (C r*q) := by
  obtain ⟨d,hn,he⟩ := h
  rw [Resolves,roots_C_mul _ hr,he,Finset.mul_sum]
  refine ⟨d,hn,Finset.sum_congr rfl fun a ha => ?_⟩
  have ht := isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha)
  have hh : C r * blade p a = blade (C r*p) a := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [mul_left_comm,mul_blade ht,mul_blade (show IsRoot (C r*p) a by
      rw [IsRoot.def,eval_mul,ht,mul_zero])]
  rw [mul_left_comm,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.LeeYang.Pole
end
