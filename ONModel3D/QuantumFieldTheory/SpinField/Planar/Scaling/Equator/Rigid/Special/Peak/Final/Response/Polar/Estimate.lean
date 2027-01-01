module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Polar.Sample
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform sixth-order estimate with a freely chosen sampling scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Set Filter Real Finset Equiv
open scoped Topology ContDiff

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f : E → ℝ} {x : E}

variable {k j : ℕ} {A B K D t h : ℝ}


theorem subset_norm (v : Fin j → E) (hv : ∀ i, ‖v i‖ ≤ 1) (hj : j ≤ 6)
    (s : Finset (Fin j)) : ‖∑ i ∈ s, (6:ℝ)⁻¹ • v i‖ ≤ 1 := by
  have hs : (s.card:ℝ) ≤ 6 := by
    exact_mod_cast (Finset.card_le_univ s).trans ((Fintype.card_fin _).le.trans hj)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (6:ℝ)⁻¹ ?_).trans ?_)
  · intro i hi
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0 < (6:ℝ)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) (hv i)
  rw [nsmul_eq_mul]
  linarith

theorem estimate (hk : 7 ≤ k) :
    ∃ A ≥ (1:ℝ), ∀ {f : E → ℝ} {B D h : ℝ}, ContDiff ℝ ∞ f →
      Small f B → High k f D → h ∈ Ioc (0:ℝ) 1 → ∀ j ≤ 6, ∀ v : Fin j → E,
      (∀ i, ‖v i‖ ≤ 1) → |iteratedFDeriv ℝ j f 0 v| * h^6 ≤ A * (B+h^k*D) := by
  obtain ⟨A,hA,h⟩ := sample (E := E) (show 2 ≤ k by omega)
  have ha : 1 ≤ ((6:ℕ).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos 6
  refine ⟨6^6*2^6*(6:ℕ).factorial*A,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (one_le_pow₀ one_le_two)) ha) hA,?_⟩
  intro f B D t hf hb hd ht j hj v hv
  have hB := (abs_nonneg _).trans (hb 0 (by simp))
  have hD := (abs_nonneg _).trans (hd 0 (by simp) 0 (by simp))
  have hp := ht.1
  let u := fun i => (6:ℝ)⁻¹ • v i
  let W := A*(B+t^k*D)*j.factorial
  have hg (s : Finset (Fin j)) :
      |iteratedFDeriv ℝ j f 0 (fun _ => ∑ i ∈ s, u i)| ≤ W / t^j :=
    (le_div_iff₀ (by positivity)).mpr
      (h hf hb hd ht _ (subset_norm v hv hj s) j (by omega))
  have he := price _ u (symmetry hf 0 u) hg
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at he
  have hh : |iteratedFDeriv ℝ j f 0 v| = (6:ℝ)^j * |iteratedFDeriv ℝ j f 0 u| := by
    simpa only [u,smul_inv_smul₀ (by norm_num : (6:ℝ) ≠ 0),
      abs_of_pos (by norm_num : (0:ℝ) < 6)] using scalar (iteratedFDeriv ℝ j f 0) u 6
  rw [hh,mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le ht.2 hj) (abs_nonneg _)).trans he)
    (by positivity : (0:ℝ) ≤ 6^j)).trans ?_
  have hfac : (j.factorial:ℝ) ≤ (6:ℕ).factorial := by
    exact_mod_cast Nat.factorial_le hj
  unfold W
  have hh' := zero_le_one.trans hA
  refine le_trans (b := (6:ℝ)^6*(2^6*(A*(B+t^k*D)*(6:ℕ).factorial))) ?_ (le_of_eq (by ring))
  gcongr <;> norm_num

end Polar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
