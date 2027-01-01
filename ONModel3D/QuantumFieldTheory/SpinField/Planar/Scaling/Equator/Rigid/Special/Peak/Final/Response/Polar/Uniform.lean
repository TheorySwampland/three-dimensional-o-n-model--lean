module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Arbitrary inverse-power accuracy survives six differentiations if
seventh derivatives have a common polynomial bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

variable {k j : ℕ} {A B K D t h : ℝ}


theorem truncation :
    ∃ A ≥ (1:ℝ), ∀ {f g : E → ℝ} {B D ℓ : ℝ} {m : ℕ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ g → 1 ≤ ℓ → High 7 f D → High 7 g D →
      Small (f-g) (B/ℓ^(7*m)) → ∀ j ≤ 6, ∀ v : Fin j → E, (∀ i, ‖v i‖ ≤ 1) →
      |iteratedFDeriv ℝ j f 0 v - iteratedFDeriv ℝ j g 0 v| ≤ A * (B+(D+D))/ℓ^m := by
  obtain ⟨A,hA,h⟩ := estimate (E := E) (le_refl 7)
  refine ⟨A,hA,?_⟩
  intro f g B D ℓ m hf hg hℓ hd hd' he j hj v hv
  have ht : High 7 (f-g) (D+D) := by
    intro x hx u hu
    rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)),
      Pi.sub_apply,_root_.sub_apply]
    exact (abs_sub ..).trans (add_le_add (hd _ hx _ hu) (hd' _ hx _ hu))
  have hp := zero_lt_one.trans_le hℓ
  have hw : (ℓ^m)⁻¹ ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,inv_le_one_of_one_le₀ (one_le_pow₀ hℓ)⟩
  have hb := h (f := f-g) (hf.sub hg) he ht hw j hj v hv
  rw [iteratedFDeriv_sub (hf.of_le (by simp)) (hg.of_le (by simp)),
    Pi.sub_apply,_root_.sub_apply,Nat.mul_comm 7 m,pow_mul,
    ← le_div_iff₀ (by positivity : 0 < ((ℓ^m)⁻¹)^6)] at hb
  exact hb.trans_eq (by field_simp)

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
