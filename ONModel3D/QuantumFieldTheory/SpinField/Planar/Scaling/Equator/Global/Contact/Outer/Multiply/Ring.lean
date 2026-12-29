module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Amplitude
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Plane.Swap

/-! The reference amplitude is the square root of the true conditional
law given the measured ring. Null ring cells use the zero kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp

open Matrix Finset

variable {X U Y I : Type} [Fintype X] [Fintype U] [Fintype Y]
    [DecidableEq U] [DecidableEq I] {p : Matrix (X × U) Y ℝ}

def row (p : Matrix (X × U) Y ℝ) (x : X × U) := ∑ y, p x y

def weight (p : Matrix (X × U) Y ℝ) (u : U) := ∑ x, row p (x,u)

def conditional (p : Matrix (X × U) Y ℝ) (u : U) (x : X) :=
  row p (x,u) / weight p u

def slice (p : Matrix (X × U) Y ℝ) (u : U) : Matrix X Y ℝ :=
  .of fun x y => p (x,u) y

omit [Fintype U] [DecidableEq U] in
theorem weight_nonneg (hp : ∀ x y, 0 ≤ p x y) (u : U) : 0 ≤ weight p u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _

omit [Fintype U] [DecidableEq U] in
theorem conditional_nonneg (hp : ∀ x y, 0 ≤ p x y) (u : U) (x : X) :
    0 ≤ conditional p u x :=
  div_nonneg (sum_nonneg fun _ _ => hp _ _) (weight_nonneg hp u)

omit [Fintype U] [DecidableEq U] in
theorem conditional_total (p : Matrix (X × U) Y ℝ) (u : U) :
    (∑ x, conditional p u x) ≤ 1 := by
  simp only [conditional,← sum_div]
  change weight p u / weight p u ≤ 1
  by_cases h : weight p u = 0
  · simp [h]
  exact (div_self h).le

omit [Fintype U] [DecidableEq U] in
theorem weight_mul_conditional (hp : ∀ x y, 0 ≤ p x y) (u : U) (x : X) :
    weight p u * conditional p u x = row p (x,u) := by
  by_cases h : weight p u = 0
  · have hx : row p (x,u) ≤ weight p u :=
      single_le_sum (f := fun v => row p (v,u)) (fun _ _ => sum_nonneg fun _ _ => hp _ _)
        (mem_univ _)
    rw [h, zero_mul]
    exact le_antisymm (sum_nonneg fun _ _ => hp _ _) (hx.trans_eq h)
  exact mul_div_cancel₀ _ h

omit [DecidableEq U] in
theorem sum_weight (p : Matrix (X × U) Y ℝ) :
    (∑ u, weight p u) = ∑ z, ∑ y, p z y := by
  rw [Fintype.sum_prod_type_right]
  rfl

omit [Fintype U] [DecidableEq U] in
theorem mass_conditional (p : Matrix (X × U) Y ℝ) (a : X × U → I) (u : U) (i : I) :
    mass (conditional p u) (fun x => a (x,u)) i =
      (∑ x, if a (x,u) = i then row p (x,u) else 0) / weight p u := by
  simp only [mass,conditional,sum_div,ite_div,zero_div]

theorem rate_eq (hp : ∀ x y, 0 ≤ p x y) (a : X × U → I) (u : U) (x : X) :
    conditional p u x / mass (conditional p u) (fun z => a (z,u)) (a (x,u)) =
      row p (x,u) / Redraw.mass (Label.tag a) (row p) (a (x,u),u) := by
  rw [mass_conditional, Label.mass_tag, conditional]
  by_cases h : weight p u = 0
  · have he := (weight_mul_conditional hp u x).symm
    rw [h,zero_mul] at he
    rw [he,zero_div,zero_div,zero_div]
  exact div_div_div_cancel_right₀ h _ _

theorem slice_redraw (hp : ∀ x y, 0 ≤ p x y) (a : X × U → I) (u : U) (x : X) (y : Y) :
    conditional p u x / mass (conditional p u) (fun z => a (z,u)) (a (x,u)) *
      mass ((slice p u).col y) (fun z => a (z,u)) (a (x,u)) =
    Redraw.redrawLeft (Label.tag a) (row p) (fun w => p w.1 w.2) ((x,u),y) := by
  rw [rate_eq hp, Redraw.redrawLeft]
  change _ = row p (x,u) / Redraw.mass (Label.tag a) (row p) (a (x,u),u) *
    Redraw.mass (Label.tag a) (p.col y) (a (x,u),u)
  rw [Label.mass_tag a (p.col y)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Clamp
end
