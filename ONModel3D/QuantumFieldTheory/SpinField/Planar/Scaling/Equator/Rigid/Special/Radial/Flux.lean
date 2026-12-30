module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Conserve
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two orders of a point field and a bounded operator on the vacuum.
Far from the operator the orders agree up to the heat between them. A flux
through a plane therefore does not depend on the time at which it is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial

open Filter Set MeasureTheory UniqueCFT.Geometry.Wedge
open scoped Topology ContDiff InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H} {net : Set ℂ → VonNeumannAlgebra H}
    {A B : ℝ → VonNeumannAlgebra H} {Ω : H} {X : H →L[ℂ] H} {a s r : ℝ}

/-- The difference of the two orders on the vacuum, with a small heat factor s between
the field and the operator. -/
def twist (g : Germ R heat (Fin 3)) (X : H →L[ℂ] H) (Ω : H) (a s : ℝ) (k : Fin 3) (p : ℝ × ℂ) : H :=
  R p (g.op k (a + s) s (R (-p) (X Ω))) - heat a (X (R p (g.op k s (s + 1) (R (-p) Ω))))

/-- The flux of the time component through a plane around the operator is the energy. -/
def Germ.Flux (g : Germ R heat (Fin 3)) (X : H →L[ℂ] H) (Ω : H) (r : ℝ) : Prop :=
  ∀ a > (0:ℝ), Tendsto (fun s => ∫ y, plateAt r y • twist g X Ω a s 0 (0,y)) (𝓝[>] 0)
    (𝓝 (energy (time R) (heat a (X Ω))))

variable (g : Germ R heat (Fin 3)) (hR : Shift R)
include hR

omit [CompleteSpace H] in
theorem twist_continuous (X : H →L[ℂ] H) (Ω : H) (a s : ℝ) (k : Fin 3) :
    Continuous (twist g X Ω a s k) := by
  have h (T : H →L[ℂ] H) (v : H) : Continuous fun p => R p (T (R (-p) v)) :=
    hR.joint.comp (continuous_id.prodMk (T.continuous.comp ((hR.strong v).comp continuous_neg)))
  exact (h _ _).sub ((heat a ∘L X).continuous.comp (h _ _))

/-- The smeared comparison of the two orders. -/
theorem twist_smeared (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (h : Fin 3 → Test) (X : H →L[ℂ] H) (Ω : H) (a s : ℝ) :
    (g.heated hR hT).op h (a + s) s (X Ω) - heat a (X ((g.heated hR hT).op h s (s + 1) Ω)) =
      ∫ p, ∑ k, (h k).toFun p • twist g X Ω a s k p := by
  let S := heat a ∘L X
  have h₁ : Integrable (slice R (fun k => g.op k (a + s) s) h (X Ω)) := slice_integrable hR _ h _
  have h₂ : Integrable (slice R (fun k => g.op k s (s + 1)) h Ω) := slice_integrable hR _ h _
  change (∫ p, slice R _ h (X Ω) p) - S (∫ p, slice R _ h Ω p) = _
  rw [← S.integral_comp_comm h₂,← integral_sub h₁ (S.integrable_comp h₂)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (∑ k, _) - S (∑ k, _) = _
  rw [map_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [S.map_smul_of_tower,← smul_sub]
  rfl

/-- Far from the operator the two orders differ by at most the heat between them. -/
theorem twist_far (hg : g.Local net) (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hΩ : heat 1 Ω = Ω) (k : Fin 3) {L : ℝ} (hL : 0 < L) (hL₁ : L ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ × ℂ) (X : H →L[ℂ] H), (∃ D : Set ℂ, IsOpen D ∧ (∀ y ∈ D, L ≤ ‖y‖) ∧
        (R (-p)).conjStarAlgEquiv X ∈ net D) → ∀ a ≥ L, ∀ s ∈ Ioc (0:ℝ) L,
      ‖twist g X Ω a s k p‖ ≤ C * s * ‖X‖ * ‖Ω‖ := by
  obtain ⟨C,hC,hb⟩ := hg k L hL
  refine ⟨C,hC,fun p X ⟨D,ho,hd,hm⟩ a ha s hs => ?_⟩
  let Y := (R (-p)).conjStarAlgEquiv X
  have hY (w : H) : X (R p w) = R p (Y w) := by
    change _ = R p ((R (-p)).conjStarAlgEquiv X w)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,hR.symm]
    exact ((hR.symm p _).symm.trans ((R (-p)).symm_apply_apply _)).symm
  have h₁ : R (-p) (X Ω) = Y (heat 1 (R (-p) Ω)) := by
    rw [hT 1 zero_le_one,hΩ]
    change _ = (R (-p)).conjStarAlgEquiv X (R (-p) Ω)
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,LinearIsometryEquiv.symm_apply_apply]
  have h₂ : twist g X Ω a s k p =
      R p ((g.op k (a + s) s * Y * heat 1 - heat a * Y * g.op k s (s + 1)) (R (-p) Ω)) := by
    change R p _ - heat a (X (R p _)) = R p (g.op k (a + s) s (Y (heat 1 (R (-p) Ω))) -
      heat a (Y (g.op k s (s + 1) (R (-p) Ω))))
    rw [h₁,hY,hT a (hL.le.trans ha),map_sub]
  have hn : ‖Y‖ = ‖X‖ := StarAlgEquiv.norm_map (R (-p)).conjStarAlgEquiv X
  have h₃ := hb D ho hd Y hm a ha 1 hL₁ s hs
  rw [hn] at h₃
  rw [h₂,(R p).norm_map]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [(R (-p)).norm_map]
  exact mul_le_mul_of_nonneg_right h₃ (norm_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial
