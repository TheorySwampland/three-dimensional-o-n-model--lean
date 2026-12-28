module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Field

/-! # Conditioning on private differences with an averaged bound

Placing the outside table inside the dose estimate preserves the option
of choosing further disjoint sets of private coordinates. The pivot and
the differences remain fixed during that second reduction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

def cost (S : Finset Site) : ℝ≥0∞ := S.card * ENNReal.ofReal amplitude⁻¹

def integrate {S : Finset Site} (i : ↥S) (d : Rest i)
    (F : Coefficient → ℝ≥0∞) (a : Coefficient) : ℝ≥0∞ :=
  ∫⁻ t in Set.Icc (0 : ℝ) 1, F (patch S (dose i amplitude d t) a)

theorem measurable_integrate {S : Finset Site} (i : ↥S) (d : Rest i)
    {F : Coefficient → ℝ≥0∞} (hf : Measurable F) :
    Measurable (integrate i d F) := by
  have hm : Measurable (fun p : ℝ × Coefficient =>
      F (patch S (dose i amplitude d p.1) p.2)) :=
    hf.comp ((measurable_patch S).comp
      (((measurable_dose i amplitude d).comp measurable_fst).prodMk measurable_snd))
  exact hm.lintegral_prod_left'

theorem swap_refill (S : Finset Site)
    {F : Coefficient → ℝ≥0∞} (hf : Measurable F) :
    (∫⁻ b, F (raw b) ∂uniform) =
      ∫⁻ v : ↥S → unitInterval, ∫⁻ b,
        F (patch S (fun j => amplitude * (v j).val) (raw b)) ∂uniform ∂volume := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  rw [refresh S (F := fun b => F (raw b)) (hf.comp measurable_raw)]
  simp only [raw_refill]
  have hm : Measurable (fun p : Table × (↥S → unitInterval) =>
      F (patch S (fun j => amplitude * (p.2 j).val) (raw p.1))) :=
    hf.comp ((measurable_patch S).comp
      ((Measurable.of_eval (fun j => measurable_const.mul
        (measurable_subtypeVal.comp ((measurable_pi_apply j).comp measurable_snd)))).prodMk
        (measurable_raw.comp measurable_fst)))
  exact lintegral_lintegral_swap hm.aemeasurable

theorem average (S : Finset Site) (hS : S.Nonempty)
    {F : Coefficient → ℝ≥0∞} (hf : Measurable F) {B : ℝ≥0∞}
    (hb : ∀ i : ↥S, ∀ d ∈ cube {j : ↥S // j ≠ i},
      (∫⁻ b, integrate i d F (raw b) ∂uniform) ≤ B) :
    (∫⁻ b, F (raw b) ∂uniform) ≤ cost S * B := by
  have : SFinite uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  obtain ⟨i,hi⟩ := hS
  have : Nonempty ↥S := ⟨⟨i,hi⟩⟩
  have hm : Measurable (fun p : (↥S → ℝ) × Table => F (patch S p.1 (raw p.2))) :=
    hf.comp ((measurable_patch S).comp (measurable_fst.prodMk (measurable_raw.comp measurable_snd)))
  have hg := hm.lintegral_prod_right' (ν := uniform)
  rw [swap_refill S hf,cost,mul_assoc,← Fintype.card_coe]
  refine uniform_le hg amplitude_pos amplitude_le_one fun j d hd => ?_
  have hu : Measurable (fun p : ℝ × Table =>
      F (patch S (dose j amplitude d p.1) (raw p.2))) :=
    hm.comp (((measurable_dose j amplitude d).comp measurable_fst).prodMk measurable_snd)
  refine Eq.trans_le ?_ (hb j d hd)
  exact lintegral_lintegral_swap hu.aemeasurable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
