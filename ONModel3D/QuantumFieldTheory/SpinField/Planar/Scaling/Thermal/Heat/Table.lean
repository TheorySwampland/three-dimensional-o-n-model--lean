module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support

/-! The entire closed support of the four point windows is separated.
A common cubic change of variables keeps the two inner legs disjoint. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter QFTInfra.Foundation Set
open Infrared (Dipole Cubic)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (CubicLabel)

theorem inner_norm (f : RealTest) (h : ∀ x, 1/16 < ‖x‖ → f x = 0)
    {x} (hx : x ∈ tsupport f) : ‖x‖ ≤ 1/16 :=
  closure_minimal (s := Function.support ⇑f) (t := {x : Point 2 | ‖x‖ ≤ 1/16})
    (fun y hy => le_of_not_gt fun he => hy (h y he))
    (isClosed_le continuous_norm continuous_const) hx

theorem outer_norm (f : RealTest) (h : ∀ x, ‖x‖ ≤ 1 → f x = 0)
    {x} (hx : x ∈ tsupport f) : 1 ≤ ‖x‖ :=
  closure_minimal (s := Function.support ⇑f) (t := {x : Point 2 | 1 ≤ ‖x‖})
    (fun y hy => le_of_not_gt fun he => hy (h y he.le))
    (isClosed_le continuous_const continuous_norm) hx

private theorem rotate_mem (γ : Cubic) (f : RealTest) {x : Point 2}
    (h : x ∈ tsupport (γ.orbitProbe f)) : γ.pointEquiv x ∈ tsupport f := by
  refine closure_minimal (t := γ.pointEquiv ⁻¹' tsupport f) ?_
    ((isClosed_tsupport _).preimage γ.pointEquiv.continuous) h
  intro y hy
  exact subset_tsupport _ (show f (γ.pointEquiv y) ≠ 0 from hy)

variable {H A : Dipole} {r s : Spacing}

theorem injective (hH : H.Inside) (hi : Disjoint (tsupport ⇑H.1) (tsupport ⇑H.2))
    (hA : A.Outside) (ha : Separated A) (hrs : r.val ≤ s.val)
    (γ : Cubic) (u : Shape) (hu : u ∈ region (H.rotate γ) A) :
    Function.Injective (table r s u) := by
  have hin := hH.rotate γ
  have h₁ := inner_norm _ (fun x hx => (hin x hx).1) hu.1.1
  have h₂ := inner_norm _ (fun x hx => (hin x hx).2) hu.1.2
  have h₃ := outer_norm _ (fun x hx => (hA x hx).1) hu.2.1
  have h₄ := outer_norm _ (fun x hx => (hA x hx).2) hu.2.2
  have hx : u.1.1 ≠ u.1.2 := fun he => disjoint_left.mp hi
    (rotate_mem γ H.1 hu.1.1) (rotate_mem γ H.2 (he.symm ▸ hu.1.2))
  have hy : u.2.1 ≠ u.2.2 := fun he => disjoint_left.mp ha.apart hu.2.1 (he.symm ▸ hu.2.2)
  have h₁₂ : r.val • u.1.1 ≠ r.val • u.1.2 := fun e =>
    hx (smul_right_injective _ r.property.ne' e)
  have h₃₄ : s.val • u.2.1 ≠ s.val • u.2.2 := fun e =>
    hy (smul_right_injective _ s.property.ne' e)
  have hn {x y : Point 2} (h : ‖x‖ ≤ 1/16) (h' : 1 ≤ ‖y‖) : r.val • x ≠ s.val • y := by
    refine ne_of_apply_ne (fun z : Point 2 => ‖z‖) (ne_of_lt ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg r.property.le, Real.norm_of_nonneg s.property.le]
    exact (mul_lt_of_lt_one_right r.property (h.trans_lt (by norm_num))).trans_le
      (hrs.trans (le_mul_of_one_le_right s.property.le h'))
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [table, h₁₂, h₁₂.symm, h₃₄, h₃₄.symm,
    hn h₁ h₃, hn h₁ h₄, hn h₂ h₃, hn h₂ h₄, (hn h₁ h₃).symm,
    (hn h₁ h₄).symm, (hn h₂ h₃).symm, (hn h₂ h₄).symm] at hij ⊢

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
