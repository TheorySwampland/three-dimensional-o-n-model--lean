module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Joint

/-! The classical label includes the surrounding record. Conditional
probabilities are zero on an unused label and sum to one otherwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label

open Finset Redraw Matrix

variable {X U I : Type} [Fintype X] [Fintype U] [DecidableEq U] [DecidableEq I]

def tag (a : X × U → I) (x : X × U) : I × U := (a x,x.2)

def cond (a : X × U → I) (m : X × U → ℝ) (u : U) : Matrix X I ℝ :=
  .of fun x i => if a (x,u) = i then m (x,u) / mass (tag a) m (i,u) else 0

theorem cond_nonneg (a : X × U → I) {m : X × U → ℝ} (hm : ∀ x, 0 ≤ m x)
    (u : U) (x : X) (i : I) : 0 ≤ cond a m u x i := by
  rw [cond, of_apply]
  exact ite_nonneg (div_nonneg (hm _) (mass_nonneg _ hm _)) le_rfl

theorem cond_support (a : X × U → I) (m : X × U → ℝ)
    (u : U) (x : X) (i : I) (h : a (x,u) ≠ i) : cond a m u x i = 0 := by
  simp [cond,h]

theorem cond_tag (a : X × U → I) (m : X × U → ℝ) (x : X × U) :
    cond a m x.2 x.1 (a x) = rate (tag a) m x := by
  simp [cond, rate, tag]

theorem mass_tag (a : X × U → I) (m : X × U → ℝ) (i : I) (u : U) :
    mass (tag a) m (i,u) = ∑ x, if a (x,u) = i then m (x,u) else 0 := by
  rw [mass, fiber, sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single u]
  · simp [tag]
  · intro v _ hv
    simp [tag, hv]
  · simp

theorem cond_sum (a : X × U → I) (m : X × U → ℝ) (u : U) (i : I) :
    (∑ x, cond a m u x i) = mass (tag a) m (i,u) / mass (tag a) m (i,u) := by
  conv_rhs => lhs; rw [mass_tag]
  simp only [cond, of_apply, sum_div, ite_div, zero_div]

theorem cond_column (a : X × U → I) (m : X × U → ℝ) (u : U) (i : I) :
    (∑ x, cond a m u x i) = 0 ∨ (∑ x, cond a m u x i) = 1 := by
  rw [cond_sum]
  exact (eq_or_ne (mass (tag a) m (i,u)) 0).elim
    (fun h => Or.inl (by rw [h, zero_div])) (fun h => Or.inr (div_self h))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Label
end
