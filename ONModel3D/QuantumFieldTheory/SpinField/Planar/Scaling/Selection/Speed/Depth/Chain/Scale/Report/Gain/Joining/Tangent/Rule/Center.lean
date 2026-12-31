module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rule.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix regularization before the auxiliary stencil. The deterministic
center estimate is then uniform over all laws realizing the reference. -/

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

open Normalize (table)
open Selection.Letter.Packet.Field (discrepancy)

variable {μ : FieldLaw 2} {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {T : (I → ℝ) → Law A} {K lo M D : ℝ}

theorem integrable {X Y : Field 2 → I → ℝ} (μ : FieldLaw 2)
    (hs : Stable T K) (hx : Measurable X) (hy : Measurable Y) :
    Integrable (fun ω => variation (T (X ω)) (T (Y ω))^2) μ.toMeasure := by
  have hm : Measurable (fun ω => variation (T (X ω)) (T (Y ω))) :=
    Finset.measurable_sum _ fun a _ => (((hs.continuous a).measurable.comp hx).sub
      ((hs.continuous a).measurable.comp hy)).abs
  refine (integrable_const ((2:ℝ)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) (discrepancy _ _) _

set_option maxHeartbeats 1000000 in
theorem center (hs : Stable T K) (hl : 0 < lo) (M D : ℝ) :
    ∃ t₀ > (0:ℝ), ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ J : Type, ∀ [Fintype J],
      ∃ ξ > (0:ℝ), ∀ {μ : FieldLaw 2} {X Y : Field 2 → Slot I J → ℝ}
        {E hi V τ : ℝ}, 0 ≤ E → Measurable X → Measurable Y → τ ≤ (t^2)^2 →
        Block.Fit μ X Y lo hi M E ξ t D V τ →
      Integrable (fun ω => variation (table J t T (X ω)) (table J t T (Y ω))^2)
        μ.toMeasure ∧
      (∫ ω, variation (table J t T (X ω)) (table J t T (Y ω))^2 ∂μ.toMeasure) ≤ E/64 := by
  obtain ⟨ε,he,he'⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1/256) M
  obtain ⟨t₀,ht₀,h⟩ := Normalize.Radial.small K D hl he
  refine ⟨min t₀ 1,lt_min ht₀ one_pos,?_⟩
  intro t ht ht' J _
  have hrate := h t ht (ht'.trans (min_le_left _ _))
  have hs' := Normalize.stable J hs ht (ht'.trans (min_le_right _ _))
  let L := K * ((1+t⁻¹)/t * Fintype.card (Slot I J))
  obtain ⟨ξ,hξ,hξ'⟩ := exists_pos_mul_lt (by norm_num : (0:ℝ)<1/256) (L^2)
  refine ⟨ξ,hξ,?_⟩
  intro μ X Y E hi V τ hE hx hy htau hf
  obtain ⟨a,ha,b,hb,hd,hx',Z,hp,hp',_,_,hq,hq',hu⟩ := hf
  obtain ⟨hi,hm⟩ := mean hp hp' hq hq' (Y := fun ω => b⁻¹ • Y ω)
    ⟨hu.1,hu.2.trans htau⟩ K lo
  have hj := integrable μ hs' hx hy
  refine ⟨hj,(integral_mono hj
    ((hx'.1.const_mul (2*L^2)).add ((hi.mul_const ((a-b)^2)).const_mul 2))
      (fun ω => point hs hs' hl ht ha.1 hb.1 (X ω) (Y ω) (Z ω))).trans ?_⟩
  rw [integral_add' (hx'.1.const_mul _) ((hi.mul_const _).const_mul _),
    integral_const_mul,integral_const_mul,integral_mul_const]
  have hb' := (mul_le_mul_of_nonneg_right (hm.trans hrate) (sq_nonneg (a-b))).trans
    (mul_le_mul_of_nonneg_left hd he.le)
  refine (add_le_add (mul_le_mul_of_nonneg_left hx'.2 (by positivity))
    (mul_le_mul_of_nonneg_left hb' zero_le_two)).trans ?_
  have hw : 2*L^2*ξ+2*ε*M ≤ 1/64 := by linarith only [he',hξ']
  linarith only [mul_le_mul_of_nonneg_right hw hE]

end Rule

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
