module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Output

/-! The terminal conditional means are the same on the joint sample
and on the terminal space. This also applies to the entire terminal
sigma-algebra, where the conditional mean is the given predictor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open Letter (Word)

variable {A H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} {B : ℝ} {f : Word H k → ℝ} {G : (Site → A) → ℝ}
    {K : Site → Word H r → Law A} {q : Measure (Site → H)} {p : Measure (Site → A)}
    [IsProbabilityMeasure q] [IsProbabilityMeasure p]

theorem Predicts.project (h : Predicts K q p f G) (ho : Output K q p)
    (hf : Test f B) (hg : Integrable G p) {s : MeasurableSpace (Site → A)}
    (hs : s ≤ (MeasurableSpace.pi : MeasurableSpace (Site → A))) :
    (p[G | s]) ∘ Prod.snd =ᵐ[pair K q]
      (pair K q)[f ∘ word k Prod.fst | s.comap Prod.snd] := by
  let : MeasurableSpace (Site → A) := MeasurableSpace.pi
  have hm : s.comap (Prod.snd : (Site → H) × (Site → A) → Site → A) ≤ (inferInstance : MeasurableSpace ((Site → H) × (Site → A))) :=
    (measurable_snd.mono le_rfl hs).comap_le
  have hi : Integrable (p[G | s]) ((pair K q).map Prod.snd) := by
    rw [ho.eq]
    exact integrable_condExp
  refine ae_eq_condExp_of_forall_setIntegral_eq hm
    ((hf.comp (word_measurable k measurable_fst)).integrable (pair K q))
    (fun _ _ _ => (hi.comp_measurable measurable_snd).integrableOn) ?_
    (stronglyMeasurable_condExp.comp_measurable (comap_measurable (m := s) Prod.snd)).aestronglyMeasurable
  rintro _ ⟨u,hu,rfl⟩ _
  have he := setIntegral_map (hs u hu) hi.aestronglyMeasurable measurable_snd.aemeasurable
  rw [ho.eq,setIntegral_condExp hs hg hu] at he
  exact he.symm.trans (h.integral hf hg (hs u hu))

theorem Predicts.transfer (h : Predicts K q p f G) (ho : Output K q p)
    (hf : Test f B) (hg : Integrable G p) (hg' : Measurable G) (n : ℕ) :
    (∫ z, |G z - (p[G | MeasurableSpace.comap (window (box n)) inferInstance]) z|^2 ∂p) =
      ∫ e, |((pair K q)[f ∘ word k Prod.fst | MeasurableSpace.comap Prod.snd inferInstance]) e -
        ((pair K q)[f ∘ word k Prod.fst | MeasurableSpace.comap (word n Prod.snd) inferInstance]) e|^2
        ∂pair K q := by
  let s := MeasurableSpace.comap (window (A := A) (box n)) inferInstance
  let : MeasurableSpace (Site → A) := MeasurableSpace.pi
  have hs : s ≤ (MeasurableSpace.pi : MeasurableSpace (Site → A)) := (measurable_window (A := A) (box n)).comap_le
  let F (z : Site → A) := |G z - (p[G | s]) z|^2
  have hF : Measurable F :=
    ((hg'.sub (stronglyMeasurable_condExp.mono hs).measurable).abs).pow_const _
  have h₁ := h.project ho hf hg le_rfl
  rw [condExp_of_stronglyMeasurable le_rfl hg'.stronglyMeasurable hg] at h₁
  have h₂ := h.project ho hf hg hs
  unfold s at h₂
  rw [MeasurableSpace.comap_comp] at h₂
  calc
    _ = ∫ z, F z ∂(pair K q).map Prod.snd := by rw [ho.eq]
    _ = _ := by
      rw [integral_map measurable_snd.aemeasurable hF.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [h₁,h₂] with e he₁ he₂
      exact congrArg (fun x : ℝ => |x|^2) (congrArg₂ (· - ·) he₁ he₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
