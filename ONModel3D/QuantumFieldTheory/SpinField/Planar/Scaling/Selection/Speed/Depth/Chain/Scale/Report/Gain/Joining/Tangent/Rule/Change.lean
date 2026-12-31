module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Block.Fit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Approximation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Choice
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Coin.Pair.Result
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer a variation estimate from the smooth table to a fixed
finite lookup. The amplitude interval is common to both inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

namespace Rule

open Critical MeasureTheory Filter Reference
open Recovery.Letter Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

open Normalize (Slot)
open UniqueCFT.Report (Law)
open Draw (Stable variation)

open Normalize.Coin

variable {μ : FieldLaw 2} {A I : Type} [Fintype I] [Fintype A]
    {C N P δ V E a b : ℝ} {X Y Z : Field 2 → I → ℝ} {F U : (I → ℝ) → Law A}

private theorem compare (h : Pair.Change F U C (P*N) δ) (hN : 0 < N)
    (ha : |a| ≤ P) (hb : |b| ≤ P) (hb' : 0 < b)
    (hd : Integrable (fun ω => variation (F (X ω)) (F (Y ω))^2) μ.toMeasure)
    (hx : Block.Bound μ (fun ω => X ω - (a/b) • Y ω) (δ*E))
    (hy : Block.Bound μ (fun ω => b⁻¹ • Y ω - Z ω) δ)
    (hz : Integrable (fun ω => ‖Z ω‖^4) μ.toMeasure) (hv : (∫ ω, ‖Z ω‖^4 ∂μ.toMeasure) ≤ V) :
    (∫ ω, variation (U (X ω)) (U (Y ω))^2 ∂μ.toMeasure) ≤
      2 * (∫ ω, variation (F (X ω)) (F (Y ω))^2 ∂μ.toMeasure) +
      4 * (Fintype.card A : ℝ)^2 * (C^2 * (δ*E) + Pair.price C N δ δ V * (a-b)^2) := by
  have hp : Integrable (fun ω => Pair.price C N δ (‖b⁻¹ • Y ω-Z ω‖^2) (‖Z ω‖^4)) μ.toMeasure :=
    (integrable_const _).add (((hy.1.const_mul _).add (hz.const_mul _)).const_mul _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hd.const_mul 2).add (((hx.1.const_mul (C^2)).add (hp.mul_const ((a-b)^2))).const_mul
      (4 * (Fintype.card A : ℝ)^2))) (.of_forall fun ω => ?_)).trans ?_
  · have hr := Pair.row h hN ha hb (X ω) (b⁻¹ • Y ω) (Z ω)
    rw [smul_inv_smul₀ hb'.ne',smul_smul,← div_eq_mul_inv] at hr
    exact hr
  rw [integral_add' (hd.const_mul _) (((hx.1.const_mul _).add (hp.mul_const _)).const_mul _),
    integral_const_mul,integral_const_mul,integral_add' (hx.1.const_mul _) (hp.mul_const _),
    integral_const_mul,integral_mul_const]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) (by positivity))
  unfold Pair.price
  rw [integral_add (integrable_const _) (show Integrable
      (fun ω => C^2*(4*‖b⁻¹ • Y ω-Z ω‖^2+16/N^2*‖Z ω‖^4)) μ.toMeasure from
        ((hy.1.const_mul _).add (hz.const_mul _)).const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_add (hy.1.const_mul _) (hz.const_mul _),
    integral_const_mul,integral_const_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hy.2 (by norm_num)) (mul_le_mul_of_nonneg_left hv (by positivity)))
      (sq_nonneg _))

variable {J : Type} [Fintype J] {lo hi M t D L ξ : ℝ}
    {G : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)}

theorem transfer (hlo : 0 < lo) (hi M : ℝ) (hξ : 0 < ξ) (ht : 0 < t)
    (hV : 0 ≤ V) (hF : ∀ w, Noise.Control (fun x => (G x).mass w) L ∧
      ∀ x, ‖fderiv ℝ (fun z => (G z).mass w) x‖ ≤ L) :
    ∃ H > (0:ℝ), ∃ χ > (0:ℝ), ∃ τ > (0:ℝ), ∃ u > (0:ℝ), τ ≤ (t^2)^2 ∧ u ≤ ξ ∧
      ∀ {U : (Tag.Slot I J → ℝ) → Law (A × Tag.Bits)},
        Chain.Lookup.Approximation G L H χ U →
      ∀ {μ : FieldLaw 2} {X Y : Field 2 → Tag.Slot I J → ℝ} {E D : ℝ}, 0 ≤ E →
      Block.Fit μ X Y lo hi M E u t D V τ →
      Integrable (fun ω => variation (G (X ω)) (G (Y ω))^2) μ.toMeasure →
      (∫ ω, variation (G (X ω)) (G (Y ω))^2 ∂μ.toMeasure) ≤ E/64 →
      (∫ ω, variation (U (X ω)) (U (Y ω))^2 ∂μ.toMeasure) ≤ E/16 := by
  let C := Fintype.card (Tag.Slot I J) * L + L
  obtain ⟨N,δ,hN,hδ,hcost⟩ := Pair.budget (by norm_num : (0:ℝ) < 1/32) hV C M
    (Fintype.card (A × Tag.Bits))
  let P := |hi|+1
  refine ⟨P*N,by unfold P; positivity,δ,hδ,min δ ((t^2)^2),lt_min hδ (by positivity),
    min δ ξ,lt_min hδ hξ,min_le_right _ _,min_le_right _ _,?_⟩
  intro U hu μ X Y E D hE hf hi' he
  obtain ⟨a,ha,b,hb,hd,hx,Z,_,_,hz,hv,_,_,hy⟩ := hf
  obtain ⟨_,_,hs⟩ := hu.smooth
  have hc : Pair.Change G U C (P*N) δ :=
    Pair.change_of_slope hF hs hu.slope (fun x hx a => (hu.close x hx a).2)
  have hh {x : ℝ} (hx : x ∈ Set.Icc lo hi) : |x| ≤ P := by
    rw [abs_of_pos (hlo.trans_le hx.1)]
    exact hx.2.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have ht' := hcost (a := a) (b := b) (d := Real.sqrt E) (by rw [Real.sq_sqrt hE]; exact hd)
  rw [Real.sq_sqrt hE] at ht'
  refine (compare (Z := Z) hc hN (hh ha) (hh hb) (hlo.trans_le hb.1) hi'
    ⟨hx.1,hx.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hE)⟩
    ⟨hy.1,hy.2.trans (min_le_left _ _)⟩ hz hv).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two) ht').trans ?_
  linarith

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
