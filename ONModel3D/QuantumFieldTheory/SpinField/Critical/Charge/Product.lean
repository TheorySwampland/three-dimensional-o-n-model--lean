module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Tensor

/-! Closure under products on disjoint sets of variables, including the
linear times linear base of the induction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open Matrix

variable {ι : Type} [Fintype ι]

def dotLinear (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun x := a ⬝ᵥ x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' _ _ := dotProduct_smul _ _ _

theorem form_outer (a b x : ι → ℝ) :
    form (vecMulVec a b) x x = (x ⬝ᵥ a) * (b ⬝ᵥ x) := by
  simp only [form,mulVec,dotProduct,vecMulVec_apply,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem onePositive_cross {A : Matrix ι ι ℝ} (hs : A.IsSymm)
    (a b : ι → ℝ) (he : ∀ i j, A i j = a i * b j + b i * a j) : OnePositive A := by
  have ha : A = vecMulVec a b + vecMulVec b a := by
    ext i j
    exact he i j
  apply onePositive_of_kernel hs (dotLinear a)
  intro x hx
  change a ⬝ᵥ x = 0 at hx
  rw [ha,form,add_mulVec,dotProduct_add,← form,← form,form_outer,form_outer,
    dotProduct_comm x a,hx]
  simp

variable [DecidableEq ι] {f g : Poly ι} {d e : ℕ} {S : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
theorem Degree.empty_zero (hf : Degree (d+1) f) : f ∅ = 0 := by
  by_contra h
  simpa using hf _ h

theorem tensor_linear (hf : Degree 1 f) (hg : Degree 1 g)
    (hs : Supported S f) (ht : Supported Sᶜ g) : OnePositive (hess (tensor S f g)) := by
  apply onePositive_cross (hess_symm _) (fun i => f {i}) (fun i => g {i})
  intro i j
  change part i (part j (tensor S f g)) ∅ = _
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · rw [part_tensor_left hj,part_tensor_left hi]
    simp [tensor,hg.empty_zero,ht.zero_of_notMem (show i ∉ Sᶜ by simpa),
      ht.zero_of_notMem (show j ∉ Sᶜ by simpa)]
  · rw [part_tensor_right hj,part_tensor_left hi]
    simp [tensor,part,hs.zero_of_notMem hj]
  · rw [part_tensor_left hj,part_tensor_right hi]
    simp [tensor,part,hs.zero_of_notMem hi,mul_comm]
  · rw [part_tensor_right hj,part_tensor_right hi]
    simp [tensor,hf.empty_zero,hs.zero_of_notMem hi,hs.zero_of_notMem hj]

theorem Regular.tensor (hf : Regular d f) (hg : Regular e g)
    (hs : Supported S f) (ht : Supported Sᶜ g) : Regular (d+e) (tensor S f g) := by
  induction d generalizing f g e with
  | zero =>
    rw [tensor_comm,tensor_of_right_zero ht hf.degree,zero_add]
    exact hg.smul (hf.nonneg ∅)
  | succ d ih =>
    induction e generalizing g with
    | zero =>
      rw [tensor_of_right_zero hs hg.degree,add_zero]
      exact hf.smul (hg.nonneg ∅)
    | succ e ih' =>
      refine regular_of_parts (d := d+1+e) (tensor_nonneg hf.nonneg hg.nonneg _)
        (hf.degree.tensor hg.degree _) ?_ (fun _ => tensor_joined hf.degree hg.degree _) ?_
      · intro h
        have hd : d = 0 := by omega
        have he : e = 0 := by omega
        subst d e
        exact tensor_linear hf.degree hg.degree hs ht
      · intro i
        by_cases hi : i ∈ S
        · rw [part_tensor_left hi,show d+1+e = d+(e+1) by omega]
          exact ih (hf.partial_of_succ i) hg (hs.part i) ht
        · rw [part_tensor_right hi]
          exact ih' (hg.partial_of_succ i) (ht.part i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
