module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Variation

/-!
# Comparing two readings after exposing one block

A common block value gives a stronger bound than unrelated values.
Truncating the second reading at the size of this improvement produces
a bounded one-block test. This implements the disagreement estimate
without a choice of simultaneous couplings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe

open MeasureTheory Filter
open Gap.Report (Test)

variable {Ω : Type} [MeasurableSpace Ω] {P Q : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f g r : Ω → ℝ} {A B C D q : ℝ}

theorem single_block [Nonempty Ω] {same : Ω → Ω → Prop}
    (hf : Test f A) (hg : Test g B) (hd : 0 ≤ D)
    (he : ∀ x, f x - g x ≤ C) (ha : ∀ x y, f x - g y ≤ C + D)
    (hr : ∀ x y, same x y → g x = g y)
    (h : ∀ t, Test t D → (∀ x y, same x y → t x = t y) →
       (∫ x, t x ∂P) - (∫ y, t y ∂Q) ≤ D * q) :
    (∫ x, f x ∂P) - (∫ y, g y ∂Q) ≤ C + D * q := by
  let m := ⨅ y, g y
  have hm : BddBelow (Set.range g) :=
    ⟨-B,by rintro _ ⟨y,rfl⟩; exact (abs_le.mp (hg.2 y)).1⟩
  have hlo (y) : m ≤ g y := ciInf_le hm _
  let t := fun y => min D (g y - m)
  have ht : Test t D := by
    refine ⟨measurable_const.min (hg.1.sub measurable_const),fun y => ?_⟩
    exact abs_le.mpr ⟨(neg_nonpos.mpr hd).trans
      (le_min hd (sub_nonneg.mpr (hlo y))),min_le_left _ _⟩
  have hu (x) : f x - t x ≤ m + C := by
    have hv : f x - (C + D) ≤ m := le_ciInf fun y => by linarith [ha x y]
    unfold t
    rw [sub_le_comm]
    exact le_min (by linarith) (by linarith [he x])
  have hv (y) : m ≤ g y - t y := by
    exact le_sub_comm.mp (min_le_right _ _ : t y ≤ _)
  have h₁ := integral_mono ((hf.integrable P).sub (ht.integrable P))
    (integrable_const (m+C)) hu
  have h₂ := integral_mono (integrable_const m)
    ((hg.integrable Q).sub (ht.integrable Q)) hv
  simp only [Pi.sub_apply, integral_sub (hf.integrable P) (ht.integrable P),
    integral_sub (hg.integrable Q) (ht.integrable Q),integral_const,probReal_univ,one_smul] at h₁ h₂
  have h₃ := h t ht fun x y hxy => by unfold t; rw [hr x y hxy]
  linarith

theorem bulk_block (hf : Test f A) (hg : Test g B) (hr : Test r 1)
    (h : ∀ᵐ x ∂P, ∀ᵐ y ∂Q, f x - g y ≤ C - D * (r x + r y)) :
    (∫ x, f x ∂P) - (∫ y, g y ∂Q) ≤ C - D * ((∫ x, r x ∂P) + ∫ y, r y ∂Q) := by
  have hl : (∫ x, f x + D * r x ∂P) ≤ C + ∫ y, g y - D * r y ∂Q := by
    refine le_trans (integral_mono_ae
      ((hf.integrable P).add ((hr.integrable P).const_mul D)) (integrable_const _) ?_)
      (show (∫ _ : Ω, C + ∫ y, g y - D * r y ∂Q ∂P) =
        C + ∫ y, g y - D * r y ∂Q by rw [integral_const,probReal_univ,one_smul]).le
    filter_upwards [h] with x hx
    have he := integral_mono_ae (integrable_const (f x + D * r x - C))
      ((hg.integrable Q).sub ((hr.integrable Q).const_mul D))
      (hx.mono fun y hy => by
        simp only [Pi.sub_apply]
        linarith)
    simp only [integral_const,probReal_univ,one_smul,Pi.sub_apply] at he
    linarith
  rw [integral_add (hf.integrable P) ((hr.integrable P).const_mul D),
    integral_sub (hg.integrable Q) ((hr.integrable Q).const_mul D),
    integral_const_mul, integral_const_mul] at hl
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Probe
end
