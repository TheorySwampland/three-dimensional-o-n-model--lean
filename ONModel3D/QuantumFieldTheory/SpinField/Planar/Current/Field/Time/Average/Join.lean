module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average.Packet
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Choose

/-! Independent summation of two lists of marks, with a separate version
for the label transferred to the ordinary endpoint of the second list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average

open scoped Classical
variable {V : Type} {D : Finset Site} {k n : ℕ} {P : Site → V}
    {B C : ℝ} {R S : List V → ℝ → Prop}

def Joined (R S : List V → ℝ → Prop) (k : ℕ) (L : List V) (c : ℝ) : Prop :=
  ∃ (A M : List V) (a b : ℝ), L = A ++ M ∧ A.length = k ∧
    R A a ∧ S M b ∧ 0 ≤ a ∧ 0 ≤ b ∧ c ≤ a * b

theorem marks_append (P : Site → V) (x : Fin k → ↥D) (y : Fin n → ↥D) :
    marks P (Fin.append x y) = marks P x ++ marks P y := by
  unfold marks
  rw [List.ofFn_add]
  change (List.ofFn fun i : Fin k => P (Fin.append x y (Fin.castAdd n i)).val) ++
    (List.ofFn fun i : Fin n => P (Fin.append x y (Fin.natAdd k i)).val) = _
  simp only [Fin.append_left,Fin.append_right]

theorem Packed.join (h : Packed D P k R B) (g : Packed D P n S C) :
    Packed D P (k+n) (Joined R S k) (B*C) := by
  have hb := h.nonneg
  obtain ⟨f,hf,ha,hu⟩ := h
  obtain ⟨v,hv,he,hw⟩ := g
  let e := Fin.appendEquiv (α := ↥D) k n
  let F := fun x => f (e.symm x).1 * v (e.symm x).2
  have hF (x : Fin k → ↥D) (y : Fin n → ↥D) : F (e (x,y)) = f x * v y := by simp [F]
  refine ⟨F,fun _ => mul_nonneg (hf _) (hv _),?_,?_⟩
  · intro x
    obtain ⟨⟨u,w⟩,rfl⟩ := e.surjective x
    rw [hF]
    rintro c ⟨A,M,a,b,hm,hk,hr,hs,h₁,h₂,hc⟩
    change marks P (Fin.append u w) = _ at hm
    rw [marks_append] at hm
    obtain ⟨rfl,rfl⟩ := List.append_inj hm ((marks_length ..).trans hk.symm)
    exact hc.trans (mul_le_mul (ha u _ hr) (he w _ hs) h₂ (hf _))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [hF,← Finset.mul_sum,← Finset.sum_mul]
  exact mul_le_mul hu hw (Finset.sum_nonneg fun _ _ => hv _) hb

theorem Packed.cons (T : V → List V → ℝ → Prop) (b : ↥D → ℝ)
    (h : ∀ i : ↥D, Packed D P k (T (P i)) (b i)) :
    Packed D P (k+1) (fun L c => ∃ y K, L = y :: K ∧ T y K c) (∑ i, b i) := by
  unfold Packed at h
  choose f hf ha hb using h
  let e := Fin.consEquiv fun _ : Fin (k+1) => ↥D
  let F := fun x => f (e.symm x).1 (e.symm x).2
  have hF (y : ↥D) (x : Fin k → ↥D) : F (e (y,x)) = f y x := by simp [F]
  refine ⟨F,fun _ => hf _ _,?_,?_⟩
  · intro x
    obtain ⟨⟨y,z⟩,rfl⟩ := e.surjective x
    rw [hF]
    rintro c ⟨w,K,hk,ht⟩
    have he : marks P (e (y,z)) = P y :: marks P z := by
      simp only [marks,e,List.ofFn_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    obtain ⟨rfl,rfl⟩ := List.cons.inj (he.symm.trans hk)
    exact ha _ _ _ ht
  rw [← e.sum_comp,Fintype.sum_prod_type]
  simp only [hF]
  exact Finset.sum_le_sum fun i _ => hb i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Average
end
