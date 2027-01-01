module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Forward.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Composition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Node
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Extract

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Transport an estimate at unit directions through a moving detector by contracting all interpolation nodes before extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward

open Filter Finset Reference Meet Meet.Reading
open Center (fee contraction)
open PowerSeries WordJet
open scoped Classical

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {l : Filter ℕ} {a : ℕ → ℝ}

theorem receipt (ha : PositiveScale l a) (k M : ℕ) :
    ∃ p : ℕ, ∀ᶠ s in l, fee k * a s ^ p ≤ contraction (window a s) ^ k * a s ^ M := by
  have h := ((Shift.Scale.positive l a (by norm_num : (0:ℝ) ≤ 2)).pow k).mul
    (Shift.Scale.constant ha (abs_nonneg (fee k)))
  obtain ⟨p,hp⟩ := payment h ha M
  refine ⟨p,?_⟩
  filter_upwards [hp,ha.pos] with s hs ht
  rw [contraction,Real.exp_neg,inv_pow,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  rw [mul_comm,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)) (pow_nonneg ht.le p)).trans hs

theorem curved {T : FormalMultilinearSeries ℝ X X} {x : X} (hk : 0 < k)
    {u δ ε : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ) (hε : fee k * δ ≤ u^k * ε)
    (hx : ∀ j : ℕ, j ≤ k^2 → ‖curve k T x (u*j)‖ ≤ 1)
    (F G : FormalMultilinearSeries ℝ X E) (p q : E →L[ℝ] ℝ)
    (he : ∀ d ≤ k, ∀ y : X, ‖y‖ ≤ 1 →
      |p (F d (fun _ => y)) - q (G d (fun _ => y))| ≤ δ) :
    |p (F.comp T k (fun _ => x)) - q (G.comp T k (fun _ => x))| ≤ ε := by
  let f := read 0 p (F.comp T) x - read 0 q (G.comp T) x
  let g := fun t => read 0 p F (curve k T x t) - read 0 q G (curve k T x t)
  have h : Marginal.Grade.linked k (f,g) :=
    (Coordinate.comp F T p 0 x k).sub (Coordinate.comp G T q 0 x k)
  have hs := Center.shrink_link h u
  have ht : ∀ d ≤ k, ∀ j : ℕ, j ≤ k^2 →
      |coeff d (g (u*j))| ≤ (1+|(j:ℝ)|)^k * 1 * δ := by
    intro d hd j hj
    rw [mul_one]
    refine le_trans ?_ (le_mul_of_one_le_left hδ (one_le_pow₀
      (le_add_of_nonneg_right (abs_nonneg _))))
    dsimp only [g]
    rw [map_sub]
    cases d with
    | zero => rwa [read_zero,read_zero,sub_self,abs_zero]
    | succ d => rw [read_succ,read_succ]; exact he _ hd _ (hx _ hj)
  have he' := Center.extract_price (D := 1) (δ := δ) hs ht
  rw [coeff_rescale,abs_mul,abs_pow,abs_of_pos hu,one_mul] at he'
  have hl := le_of_mul_le_mul_left (he'.trans hε) (pow_pos hu k)
  simpa only [f,map_sub,read,coeff_mk,ite_eq_right hk.ne'] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Forward
end
