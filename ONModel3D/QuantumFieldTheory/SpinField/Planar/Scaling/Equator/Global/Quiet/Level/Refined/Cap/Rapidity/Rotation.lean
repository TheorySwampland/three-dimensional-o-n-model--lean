module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Rapidity.Invariant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! Moving the two finite-dimensional spin components backwards
along a boost cancels the derivative of the physical reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity

open Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set ℝ} {x y : E} {a t C : ℝ} {d : ℂ}
    {L D : ℝ → E →L[ℝ] ℂ}
variable [FiniteDimensional ℝ E] {W : Submodule ℝ E} {A : E →ₗ[ℝ] E}
    {F G : ℝ → E}

open Complex (I)

theorem integrate (hw : ∀ x ∈ W, A x ∈ W) (hx : x ∈ W)
    (hF : F 0 = x) (hG : G 0 = 0)
    (hd : ∀ t, HasDerivAt F (-A (G t)) t ∧ HasDerivAt G (A (F t)) t)
    (ho : IsOpen U) (hp : IsPreconnected U) (h₀ : 0 ∈ U) (ha : a ∈ U)
    (hb : ∀ t ∈ U, ‖L t‖ ≤ C)
    (hl : ∀ v ∈ W, ∀ t ∈ U, HasDerivAt (fun s => L s v) (-I*L t (A v)) t) :
    L a x = L 0 (F a) - I*L 0 (G a) := by
  let f (t : ℝ) := L t (F (a-t)) - I * L t (G (a-t))
  have hh (t : ℝ) (ht : t ∈ U) : HasDerivAt f 0 t := by
    have hv := components hw (show F 0 ∈ W by rwa [hF]) hG hd (a-t)
    have h₁ := (hd (a-t)).1.scomp t ((hasDerivAt_id' t).const_sub a)
    have h₂ := (hd (a-t)).2.scomp t ((hasDerivAt_id' t).const_sub a)
    rw [neg_smul,one_smul,neg_neg] at h₁
    rw [neg_smul,one_smul] at h₂
    have hB : ∀ᶠ s in 𝓝 t, ‖L s‖ ≤ C :=
      (ho.eventually_mem ht).mono hb
    have h₃ := moving h₁ hB (hl _ hv.1 t ht) (hl _ (hw _ hv.2) t ht).continuousAt
    have h₄ := moving h₂ hB (hl _ hv.2 t ht) (hl _ (W.neg_mem (hw _ hv.1)) t ht).continuousAt
    have h₅ := h₃.sub (h₄.const_mul I)
    rw [map_neg] at h₅
    have hI (x y : ℂ) : -I*x + y - I*(-I*y + -x) = 0 := by
      rw [mul_add I,← mul_assoc I,mul_neg I,Complex.I_mul_I]
      ring
    change HasDerivAt f (-I * L t (A (F (a-t))) + L t (A (G (a-t))) -
      I * (-I * L t (A (G (a-t))) + -(L t (A (F (a-t)))))) t at h₅
    rwa [hI] at h₅
  have he := ho.is_const_of_deriv_eq_zero hp
    (f := f) (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hh t ht).deriv) ha h₀
  simpa only [f,sub_self,sub_zero,hF,hG,map_zero,mul_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Rapidity
end
