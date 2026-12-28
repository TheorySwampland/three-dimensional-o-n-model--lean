module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Refresh.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Variation.Risk

/-! # Replacing the spins in one region by its finite record

The predictor may still use every observation in a second sigma
algebra. Both this algebra and the prediction target are allowed
in the second marginal of the joint density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh

open MeasureTheory Filter
open Compact (Joint)
open Variation (project)

variable {Ω L : Type} {A C D : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {u : Ω → L} {Y : Ω → ℝ}
    {K : Ω × Ω → ℝ}

theorem step (ha : A ≤ m) (hd : D ≤ m) (hc : C ≤ D)
    (hu : Measurable[A] u) (hk : Joint μ A D K)
    (hy : Measurable[D] Y) (hY : ∀ x, |Y x| ≤ 1) :
    risk μ (MeasurableSpace.comap u inferInstance ⊔ C) Y ≤
      risk μ (A ⊔ C) Y + 4 * ∫ q, |K q - project μ u K q| ∂μ.prod μ := by
  let W := clip ∘ μ[Y | A ⊔ C]
  have hw : Measurable[A ⊔ C] W :=
    measurable_clip.comp stronglyMeasurable_condExp.measurable
  have hT : A ⊔ C ≤ m := sup_le ha (hc.trans hd)
  have hS : MeasurableSpace.comap u inferInstance ⊔ C ≤ m :=
    sup_le (hu.comap_le.trans ha) (hc.trans hd)
  have hy' := hy.mono hd le_rfl
  have he : W =ᵐ[μ] μ[Y | A ⊔ C] := clip_ae hT hy' hY
  obtain ⟨H,hH,hb,hx⟩ := pair hw (fun _ => clip_bound _)
  have hp := observe (Variation.measurable_project (u := u) μ ha hH)
  have hq : (∫ x, (Y x - H (x,x))^2 ∂μ) = risk μ (A ⊔ C) Y := by
    simp_rw [hx]
    exact integral_congr_ae (he.mono fun x hh => by dsimp only; rw [hh])
  have ht := Variation.square_le ha hd hu hk hy hY
    (hH.mono (MeasurableSpace.prod_mono le_rfl hc) le_rfl) hb
  rw [hq] at ht
  refine le_trans ?_ ht
  rw [risk_split hS hy' hY hp (fun x => Variation.abs_project μ u hb (x,x))]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Refresh
end
