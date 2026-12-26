module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Expand
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Offset

/-! A product row annihilates a function missing any one slot of zero mass.
Pair the value in that slot with an independent value and exchange the two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset

variable {ι α : Type} [Fintype ι] [DecidableEq ι] {i : ι} {S : ι → Finset α}

def exchange (i : ι) (w : (ι → α) × α) : (ι → α) × α :=
  (Function.update w.1 i w.2,w.1 i)

omit [Fintype ι] in
theorem exchange_twice (i : ι) (w : (ι → α) × α) : exchange i (exchange i w) = w := by
  simp [exchange]

theorem exchange_mem {w : (ι → α) × α} (hw : w ∈ Fintype.piFinset S ×ˢ S i) :
    exchange i w ∈ Fintype.piFinset S ×ˢ S i := by
  obtain ⟨hw,hv⟩ := mem_product.mp hw
  have hh := Fintype.mem_piFinset.mp hw
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun j => ?_,hh i⟩
  unfold exchange
  by_cases h : j = i
  · subst j; simpa using hv
  simpa [h] using hh j

theorem sum_exchange (i : ι) (S : ι → Finset α) (f : (ι → α) → ℝ) :
    (∑ x ∈ Fintype.piFinset S, ∑ v ∈ S i, f (Function.update x i v)) =
      (#(S i):ℝ) * ∑ x ∈ Fintype.piFinset S, f x := by
  let A := Fintype.piFinset S ×ˢ S i
  have he : ∑ w ∈ A, f (exchange i w).1 = ∑ w ∈ A, f w.1 := by
    exact sum_nbij' (exchange i) (exchange i) (fun _ h => exchange_mem h)
      (fun _ h => exchange_mem h) (fun _ _ => exchange_twice _ _)
      (fun _ _ => exchange_twice _ _) (fun _ _ => rfl)
  rw [sum_product,sum_product] at he
  simpa only [exchange,sum_const,nsmul_eq_mul,← mul_sum] using he

theorem pi_kill {a : ι → α → ℝ} (hne : (S i).Nonempty)
    (ha : ∑ v ∈ S i, a i v = 0) (f : (ι → α) → ℝ)
    (hf : ∀ x v, f (Function.update x i v) = f x) :
    ∑ x ∈ Fintype.piFinset S, (∏ j, a j (x j)) * f x = 0 := by
  have hm : (0:ℝ) < #(S i) := by exact_mod_cast card_pos.mpr hne
  apply mul_left_cancel₀ hm.ne'
  rw [mul_zero,← sum_exchange]
  refine sum_eq_zero fun x _ => ?_
  have he (v : α) : (∏ j, a j (Function.update x i v j)) =
      a i v * ∏ j ∈ univ.erase i, a j (x j) := by
    rw [← mul_prod_erase _ _ (mem_univ i),Function.update_self]
    refine congrArg _ (prod_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [he,hf,← sum_mul,ha,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
