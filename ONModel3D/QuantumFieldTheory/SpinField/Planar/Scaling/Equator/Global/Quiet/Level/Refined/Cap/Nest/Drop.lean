module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Contract
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-! Restrict an arbitrary Hilbert reading to a nested algebra by
an adjoint contraction on the quarter vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

private theorem extend {E : Type} [AddCommGroup E] [Module ℂ E]
    (T : E →ₗ[ℂ] H) (L : E →ₗ[ℂ] ℂ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ e, ‖L e‖ ≤ C * ‖T e‖) :
    ∃ w : H, ‖w‖ ≤ C ∧ ∀ e, L e = ⟪w,T e⟫_ℂ := by
  obtain ⟨g,hg⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have he (x : LinearMap.range T) : T (g x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hg x)
  have hb (x : LinearMap.range T) : ‖(L.comp g) x‖ ≤ C*‖x‖ :=
    (h _).trans_eq (by rw [he]; rfl)
  let J := (L.comp g).mkContinuous C hb
  obtain ⟨V,hV,hN⟩ := exists_extension_norm_eq (LinearMap.range T) J
  let w := (InnerProductSpace.toDual ℂ H).symm V
  refine ⟨w,((InnerProductSpace.toDual ℂ H).symm.norm_map V).trans_le
    (hN.trans_le ((L.comp g).mkContinuous_norm_le hc hb)),fun e => ?_⟩
  have hz := h (g (T.rangeRestrict e) - e)
  rw [map_sub,map_sub,he,show (T.rangeRestrict e).val = T e from rfl,sub_self,norm_zero,mul_zero,
    norm_le_zero_iff,sub_eq_zero] at hz
  exact hz.symm.trans ((hV (T.rangeRestrict e)).symm.trans InnerProductSpace.toDual_symm_apply.symm)

def Reads (_hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (a z : H) : Prop :=
  ∀ Y ∈ D, ⟪a,Quarter.test u v Y (π/2)⟫_ℂ = ⟪z,Quarter.test r t Y (π/2)⟫_ℂ

theorem drop (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (a : H) :
    ∃ z : H, ‖z‖ ≤ ‖a‖ ∧ Reads hi r t u v a z := by
  let L : D.toStarSubalgebra →ₗ[ℂ] B.toStarSubalgebra :=
    ⟨⟨fun Y => ⟨Y.val,hi Y.property⟩,fun _ _ => rfl⟩,fun _ _ => rfl⟩
  obtain ⟨z,hz,he⟩ := extend (map r t)
    ((innerSL ℂ a).toLinearMap.comp ((map u v).comp L)) (norm_nonneg a) (fun Y =>
      (norm_inner_le_norm a _).trans (mul_le_mul_of_nonneg_left
        (monotone hi r t u v Y.property) (norm_nonneg _)))
  refine ⟨z,hz,fun Y hY => ?_⟩
  have hh := he ⟨star Y,star_mem hY⟩
  change ⟪a,Quarter.test u v (star (star Y)) (π/2)⟫_ℂ =
    ⟪z,Quarter.test r t (star (star Y)) (π/2)⟫_ℂ at hh
  rwa [star_star] at hh

theorem Reads.pairs {hi : D ≤ B} (h : Reads hi r t u v a z) (hx : Quarter.Pairs u v x a 1) :
    Quarter.Pairs r t x z 1 := by
  intro Y hY
  rw [hx Y (hi hY),← inner_conj_symm,h Y hY,inner_conj_symm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
