module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth.Pair
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! Once the heights are well separated, a permutation regroups the outer
insertions into two positive probes, with one inverted about the tensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth

open QFTInfra.Foundation

variable {n : ℕ} {y : Config 2 n}

/-- A fixed vertical gap between any two distinct indices. -/
def Gap (y : Config 2 n) : Prop :=
  ∀ i j, i ≠ j → 8 < |y i 0 - y j 0|

theorem Gap.injective (hy : Gap y) : Function.Injective y := by
  intro i j he
  by_contra hn
  have h := hy i j hn
  rw [he,sub_self,abs_zero] at h
  norm_num at h

theorem Gap.shift (hy : Gap y) (u : Point 2) : Gap (fun i => y i + u) := by
  intro i j hij
  simp only [Pi.add_apply,add_sub_add_right_eq_sub]
  exact hy i j hij

private theorem partition (f : Fin n → Prop) :
    ∃ a b : ℕ, ∃ e : Fin (a+b) ≃ Fin n, (∀ i, f (e (Fin.castAdd b i))) ∧
      ∀ j, ¬f (e (Fin.natAdd a j)) := by
  classical
  let L := (Fintype.equivFin {i // f i}).symm
  let R := (Fintype.equivFin {i // ¬f i}).symm
  let e := finSumFinEquiv.symm.trans ((Equiv.sumCongr L R).trans (Equiv.sumCompl f))
  refine ⟨_,_,e,fun i => ?_,fun j => ?_⟩
  · simp only [e,Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact (L i).property
  · simp only [e,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
    exact (R j).property

private def bundle (l : Fin n → Fin 2) (y : Config 2 n) (hp : ∀ i, 4 < y i 0)
    (hg : Gap y) : Probe :=
  ⟨n,l,y,fun i => by linarith [hp i],fun i j he => by
    by_contra hn
    have h := hg i j hn
    change y i 0 = y j 0 at he
    rw [he,sub_self,abs_zero] at h
    norm_num at h⟩

private theorem bundle_high (l : Fin n → Fin 2) (hp : ∀ i, 4 < y i 0) (hg : Gap y) :
    High (bundle l y hp hg) := by
  refine ⟨hp,fun i j hij => ?_⟩
  refine lt_of_lt_of_le ?_ (norm_le_pi_norm (y i - y j) 0)
  rw [Pi.sub_apply,Real.norm_eq_abs]
  linarith [hg i j hij]

theorem split (l : Fin n → Fin 2) (h : Gap (Fin.cons center y)) :
    ∃ (p q : Probe) (e : Fin (p.n+q.n) ≃ Fin n), High p ∧ High q ∧
      l ∘ e = Fin.append p.label q.label ∧ y ∘ e = pair p q 0 0 := by
  have h₀ (i : Fin n) : 8 < |y i 0 - center 0| := by
    simpa only [Fin.cons_succ,Fin.cons_zero] using h i.succ 0 i.succ_ne_zero
  have hy : Gap y := fun i j hij => by
    simpa only [Fin.cons_succ] using h i.succ j.succ ((Fin.succ_injective n).ne hij)
  obtain ⟨a,b,e,he,hf⟩ := partition fun i => y i 0 < center 0
  let s := fun i => e (Fin.castAdd b i)
  let t := fun j => e (Fin.natAdd a j)
  let u := fun i => -y (s i) + (center + center)
  let v := fun j => y (t j)
  have hu (i : Fin a) : 4 < u i 0 := by
    have he' : y (s i) 0 < center 0 := he i
    have hh := h₀ (s i)
    rw [abs_of_neg (sub_neg.mpr he')] at hh
    simp only [u,Pi.add_apply,Pi.neg_apply]
    linarith [center_zero]
  have hv (j : Fin b) : 4 < v j 0 := by
    have hf' : center 0 ≤ y (t j) 0 := le_of_not_gt (hf j)
    have hh := h₀ (t j)
    rw [abs_of_nonneg (sub_nonneg.mpr hf')] at hh
    unfold v
    linarith [center_zero]
  have hu' : Gap u := by
    intro i j hij
    have hs : s i ≠ s j := fun he => hij (Fin.castAdd_injective _ _ (e.injective he))
    simp only [u,Pi.add_apply,Pi.neg_apply,add_sub_add_right_eq_sub,neg_sub_neg]
    exact hy _ _ hs.symm
  have hv' : Gap v := fun i j hij =>
    hy (t i) (t j) fun he => hij (Fin.natAdd_injective _ _ (e.injective he))
  let p := bundle (l ∘ s) u hu hu'
  let q := bundle (l ∘ t) v hv hv'
  refine ⟨p,q,e,bundle_high _ hu hu',bundle_high _ hv hv',?_,?_⟩
  · funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      rfl
  · funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k
    · rw [pair,Fin.append_left]
      change y (s i) = -(-y (s i) + (center+center)) + (center+center) + 0
      abel
    · rw [pair,Fin.append_right,add_zero]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Smooth
end
