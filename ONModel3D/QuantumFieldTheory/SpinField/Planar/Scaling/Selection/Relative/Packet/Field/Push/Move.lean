module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mixture.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step

/-! Move the finite event instead of choosing translated versions
of the local observable. The observed mark then moves onto its child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open StatisticalMechanics Filter Stress
open Meet.Restart.Layer (translate event_translate)
open Finset

def mark (W : Reader A) (V : Field 2 → A → ℝ) (S : Finset Site)
    (x : ↥S → A) (u : Site) (ω : Field 2) :=
  if h : u ∈ S then
    V (ω.comp (Reference.translate u)) (x ⟨u,h⟩) / (W.sensor.read ω u).mass (x ⟨u,h⟩)
  else 0

def moved (W : Reader A) (H : Field 2 → ℝ) (V : Field 2 → A → ℝ)
    (S : Finset Site) (x : ↥S → A) (u : Site) (ω : Field 2) :=
  (H (ω.comp (Reference.translate u)) + mark W V S x u ω) * probability W S x ω

theorem shifted (W : Reader A) (H : Field 2 → ℝ) (V : Field 2 → A → ℝ)
    (S : Finset Site) (x : ↥S → A) (u : Site) (ω : Field 2) :
    score W H V (move (-u) S) (x ∘ (moveIndex (-u) S).symm) 0
      (ω.comp (Reference.translate u)) = moved W H V S x u ω := by
  have hp : probability W (move (-u) S) (x ∘ (moveIndex (-u) S).symm)
      (ω.comp (Reference.translate u)) = probability W S x ω := by
    symm
    refine Fintype.prod_equiv (moveIndex (-u) S) _ _ fun i => ?_
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    have he : (Reference.translate u).comp (Reference.translate (-u + i.val)) =
        Reference.translate i.val := by
      rw [← Reference.translate_add,add_neg_cancel_left]
    change _ = (W.law (ω.comp ((Reference.translate u).comp
      (Reference.translate (-u+i.val))))).mass (x i)
    rw [he]
    rfl
  have hm : 0 ∈ move (-u) S ↔ u ∈ S := by simpa using mem_move (-u) u (Λ := S)
  rw [score,moved,mark,hp]
  by_cases hu : u ∈ S
  · rw [dite_eq_left hu,dite_eq_left (hm.mpr hu)]
    have he : (⟨0,hm.mpr hu⟩ : ↥(move (-u) S)) = moveIndex (-u) S ⟨u,hu⟩ :=
      Subtype.ext (neg_add_cancel u).symm
    rw [he,Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  rw [dite_eq_right hu,dite_eq_right (mt hm.mp hu)]

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A}
    {H : Field 2 → ℝ} {V : Field 2 → A → ℝ} {F : Hilbert q}
    {m : ℕ} {Δ : ℝ}

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem child_weight (hμ : ConformalLaw μ Δ) (W : Reader A)
    (hH : Measurable H) (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (S : Finset Site) (x : ↥S → A) (u : Site) (m : ℕ) :
    Integrable (fun ω => moved W H V S x u (Sensor.D Δ m ω)) μ.toMeasure := by
  refine ((Mixture.preserving hμ m u).integrable_comp_of_integrable
    (score_integrable μ W hH hV hb (move (-u) S) (x ∘ (moveIndex (-u) S).symm))).congr ?_
  exact .of_forall fun ω => shifted W H V S x u (Sensor.D Δ m ω)

theorem shift_pair (h : Report μ W F H V) (hμ : ConformalLaw μ Δ) (hh : Homogeneous q)
    (hH : Measurable H) (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B) (hs : ∀ ω, ∑ b, V ω b = 0)
    (S : Finset Site) (x : ↥S → A) (u : Site) (m : ℕ) :
    (∫ σ in event S x, (translate hh u F) σ ∂q.toMeasure) =
      ∫ ω, moved W H V S x u (Sensor.D Δ m ω) ∂μ.toMeasure := by
  let Z := move (-u) S
  let y := x ∘ (moveIndex (-u) S).symm
  rw [event_translate hh]
  refine (L2.inner_indicatorConstLp_one (measurable_event Z y)
    (measure_ne_top _ _) F).symm.trans ((any_word h hH hV hb hs Z y).trans ?_)
  have hi := Mixture.preserving hμ m u
  conv_lhs => rw [← hi.map_eq]
  rw [integral_map hi.measurable.aemeasurable (by
    rw [hi.map_eq]
    exact (score_integrable μ W hH hV hb Z y).aestronglyMeasurable)]
  exact integral_congr_ae (.of_forall fun ω => shifted W H V S x u (Sensor.D Δ m ω))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
