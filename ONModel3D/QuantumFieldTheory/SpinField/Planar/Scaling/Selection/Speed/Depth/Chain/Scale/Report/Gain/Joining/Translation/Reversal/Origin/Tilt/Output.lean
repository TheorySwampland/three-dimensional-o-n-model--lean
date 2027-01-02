module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Edge.Design

/-! Use one site test on every subdomain, including prescribed words on the same inner set and the constant test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask

open Finset
open Shield.Frontier.Letter.Activation.Record (prescribe)
open scoped Classical

variable {A : Type} [Fintype A] {X R : Finset Site}

def sumRead (P : (↥X → A) → ℝ) (g : Site → A → ℝ) :=
  ∑ c, P c * ∏ i : ↥X, g i.val (c i)

def pinFactor (p : ↥R → A) (i : Site) (a : A) : ℝ :=
  if hi : i ∈ R then if a = p ⟨i,hi⟩ then 1 else 0 else 1

omit [Fintype A] in
theorem pin_product (h : R ⊆ X) (p : ↥R → A) (c : ↥X → A) :
    (∏ i : ↥X, pinFactor p i.val (c i)) = prescribe h p c := by
  unfold prescribe
  split
  · rename_i he
    refine prod_eq_one fun i _ => ?_
    by_cases hi : i.val ∈ R
    · have h' : c i = p ⟨i.val,hi⟩ := congrFun he ⟨_,hi⟩
      rw [pinFactor,dite_eq_left hi,ite_eq_left h']
    exact dite_eq_right hi
  rename_i he
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  apply prod_eq_zero (mem_univ (⟨i.val,h i.property⟩ : ↥X))
  rw [pinFactor,dite_eq_left i.property]
  exact ite_eq_right hi

theorem sum_pin (h : R ⊆ X) (p : ↥R → A) (P : (↥X → A) → ℝ) :
    sumRead P (pinFactor p) = ∑ c, P c * prescribe h p c := by
  exact sum_congr rfl fun c _ => congrArg (P c * ·) (pin_product h p c)

theorem sum_unit (P : (↥X → A) → ℝ) : sumRead P (fun _ _ => 1) = ∑ c, P c := by
  simp only [sumRead,prod_const_one,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask
end
