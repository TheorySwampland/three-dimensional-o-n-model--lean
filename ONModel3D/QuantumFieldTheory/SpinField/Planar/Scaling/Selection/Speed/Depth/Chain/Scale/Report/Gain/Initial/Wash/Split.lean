module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

/-! Independent letters with different laws. Two readings of disjoint
sets of letters have the product of their means, and a mean only
depends on the laws of the letters that are read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open scoped Classical

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {m m' : I → A → ℝ} {S : I → Prop}
    {F H : (I → A) → ℝ}

/-- The reading only uses the letters at the places of S. -/
def ReadsOn (S : I → Prop) (F : (I → A) → ℝ) : Prop :=
  ∀ y z : I → A, (∀ i, S i → y i = z i) → F y = F z

theorem split_sum (hF : ReadsOn S F) (hH : ReadsOn (fun i => ¬ S i) H) (y₀ : I → A) :
    let e := Equiv.piEquivPiSubtypeProd S fun _ => A
    (∑ y, (∏ i, m i (y i)) * (F y * H y)) =
      (∑ u : {i // S i} → A, (∏ i, m i.1 (u i)) * F (e.symm (u,fun i => y₀ i))) *
        ∑ v : {i // ¬ S i} → A, (∏ i, m i.1 (v i)) * H (e.symm (fun i => y₀ i,v)) := by
  intro e
  rw [← e.symm.sum_comp,Fintype.sum_prod_type,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  have h₁ (i : {i // S i}) (w : {i // ¬ S i} → A) : e.symm (u,w) i.1 = u i := by
    simp [e,Equiv.piEquivPiSubtypeProd,i.2]
  have h₂ (i : {i // ¬ S i}) (w : {i // S i} → A) : e.symm (w,v) i.1 = v i := by
    simp [e,Equiv.piEquivPiSubtypeProd,i.2]
  have hp : (∏ i, m i (e.symm (u,v) i)) =
      (∏ i : {i // S i}, m i.1 (u i)) * ∏ i : {i // ¬ S i}, m i.1 (v i) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype S]
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by rw [h₁]
    · exact Finset.prod_congr rfl fun i _ => by rw [h₂]
  rw [hp,hF (e.symm (u,v)) (e.symm (u,fun i => y₀ i)) fun i hi =>
      (h₁ ⟨i,hi⟩ _).trans (h₁ ⟨i,hi⟩ _).symm,
    hH (e.symm (u,v)) (e.symm (fun i => y₀ i,v)) fun i hi =>
      (h₂ ⟨i,hi⟩ _).trans (h₂ ⟨i,hi⟩ _).symm]
  ring

private theorem rest_total (hm : ∀ i, ∑ a, m i a = 1) (T : I → Prop) [DecidablePred T] :
    (∑ v : {i // T i} → A, ∏ i, m i.1 (v i)) = 1 := by
  rw [← Fintype.prod_sum fun (i : {i // T i}) a => m i.1 a]
  exact Finset.prod_eq_one fun i _ => hm i.1

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem reads_const (T : I → Prop) (c : ℝ) : ReadsOn T (fun _ : I → A => c) := fun _ _ _ => rfl

theorem mean_split (hm : ∀ i, ∑ a, m i a = 1) (hF : ReadsOn S F) (y₀ : I → A) :
    (∑ y, (∏ i, m i (y i)) * F y) = ∑ u : {i // S i} → A, (∏ i, m i.1 (u i)) *
      F ((Equiv.piEquivPiSubtypeProd S fun _ => A).symm (u,fun i => y₀ i)) := by
  have h := split_sum (m := m) hF (reads_const (A := A) (fun i => ¬ S i) 1) y₀
  simp only [mul_one,rest_total hm,mul_one] at h
  exact h

/-- Readings of disjoint sets of independent letters are independent. -/
theorem mean_mul (hm : ∀ i, ∑ a, m i a = 1) (hF : ReadsOn S F)
    (hH : ReadsOn (fun i => ¬ S i) H) :
    (∑ y, (∏ i, m i (y i)) * (F y * H y)) =
      (∑ y, (∏ i, m i (y i)) * F y) * ∑ y, (∏ i, m i (y i)) * H y := by
  rcases isEmpty_or_nonempty (I → A) with h | ⟨⟨y₀⟩⟩
  · simp
  have h₁ := split_sum (m := m) hF hH y₀
  have h₂ := split_sum (m := m) hF (reads_const (A := A) (fun i => ¬ S i) 1) y₀
  have h₃ := split_sum (m := m) (reads_const (A := A) S 1) hH y₀
  simp only [mul_one,one_mul,rest_total hm] at h₂ h₃
  rw [h₁,h₂,h₃]

/-- The mean only uses the laws of the letters that are read. -/
theorem mean_congr (hm : ∀ i, ∑ a, m i a = 1) (hm' : ∀ i, ∑ a, m' i a = 1)
    (hF : ReadsOn S F) (he : ∀ i, S i → m i = m' i) :
    (∑ y, (∏ i, m i (y i)) * F y) = ∑ y, (∏ i, m' i (y i)) * F y := by
  rcases isEmpty_or_nonempty (I → A) with h | ⟨⟨y₀⟩⟩
  · simp
  rw [mean_split hm hF y₀,mean_split hm' hF y₀]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [he i.1 i.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
