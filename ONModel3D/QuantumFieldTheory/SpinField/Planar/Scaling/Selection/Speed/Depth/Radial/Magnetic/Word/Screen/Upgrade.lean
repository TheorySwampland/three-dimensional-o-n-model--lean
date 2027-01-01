module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Primitive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen.Truncate

/-! Upgrade a dual comparison to second moment control on every recorded row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset WordJet PowerSeries
open WordJet.Refine (project)
open WordJet.Shield (Near project_const project_eq)
open scoped Classical

variable {Ω B : Type} [Fintype Ω] {p : Ω → ℝ} {b : Ω → B}
    {F G : Ω → Direction} {d k : ℕ} {δ η K : ℝ}

theorem Variation.first (h : Variation p b F G k δ) (hp : ∀ x ∈ univ, 0 ≤ p x)
    (hf : On b F) :
    ∑ x, p x * testNorm k 1 (F x - project univ p b G x) ≤ (k+1:ℝ)*δ := by
  simp only [norm_sum,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun i hi => h.test hp hf (mem_range_succ_iff.mp hi)).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

theorem Variation.upgrade (h : Variation p b F G k δ) (hp : ∀ x ∈ univ, 0 ≤ p x)
    (hf : On b F) {R t : ℝ} (ht : 0 < t)
    (ha : ∑ x, p x * testNorm k 1 (F x)^4 ≤ K)
    (hg : ∑ x, p x * testNorm k 1 (G x)^4 ≤ R)
    (he : t*((k+1:ℝ)*δ) + 16*(K+R)/t^2 ≤ η^2) :
    Near univ p k F (project univ p b G) η := by
  have hb := (Shield.project_fourth hp k b G).trans hg
  have hm := diff_sum hp k ha hb
  have hn := h.first hp hf
  refine le_trans ?_ ((add_le_add (mul_le_mul_of_nonneg_left hn ht.le)
    (div_le_div_of_nonneg_right hm (sq_nonneg t))).trans he)
  rw [mul_sum,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x hx => ?_
  refine (mul_le_mul_of_nonneg_left (truncate _ (apply_nonneg _ _) ht) (hp x hx)).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
