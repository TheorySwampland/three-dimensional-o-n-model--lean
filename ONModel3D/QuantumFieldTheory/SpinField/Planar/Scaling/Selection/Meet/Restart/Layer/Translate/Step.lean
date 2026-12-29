module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Alignment

/-! A unit translation of the reported field corresponds to a
translation by one block width of the underlying letters. Finite
columns suffice to identify the two posterior functions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

open StatisticalMechanics MeasureTheory Reference Reading Reading.Orbit Filter Finset
open Recovery.Layer.Band
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Function

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} (hk : K.push q = q)

omit [Fintype A] [Nonempty A] in
theorem event_translate (hh : Homogeneous q) (u : Site) (S : Finset Site)
    (v : ↥S → A) (f : Hilbert q) :
    (∫ x in event S v, (translate hh u f) x ∂q.toMeasure) =
      ∫ x in event (move (-u) S) (v ∘ (moveIndex (-u) S).symm), f x ∂q.toMeasure := by
  let V := event (move (-u) S) (v ∘ (moveIndex (-u) S).symm)
  have he : Reference.shift (-u) ⁻¹' event S v = V := by
    ext x
    constructor
    · intro h
      change (move (-u) S).restrict x = v ∘ (moveIndex (-u) S).symm
      funext j
      obtain ⟨i,rfl⟩ := (moveIndex (-u) S).surjective j
      exact (congrFun (show S.restrict (Reference.shift (-u) x) = v from h) i).trans
        (congrArg v ((moveIndex (-u) S).symm_apply_apply i)).symm
    intro h
    change S.restrict (Reference.shift (-u) x) = v
    funext i
    exact (congrFun (show (move (-u) S).restrict x = _ from h)
      (moveIndex (-u) S i)).trans (congrArg v ((moveIndex (-u) S).symm_apply_apply i))
  have hm := shift_preserves hh (-u)
  have hc := (Lp.memLp (translate hh u f)).aestronglyMeasurable
  have hi := setIntegral_map (μ := q.toMeasure) (measurable_event S v)
    (f := ⇑(translate hh u f)) (by rw [hm.map_eq]; exact hc) hm.measurable.aemeasurable
  rw [hm.map_eq,he] at hi
  refine hi.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  refine (hm.quasiMeasurePreserving.ae_eq_comp (translate_ae hh u f)).trans (.of_forall fun x => ?_)
  exact congrArg f (funext fun i => congrArg x (neg_add_cancel_left u i))

theorem translate_step (hk : K.push q = q) (hh : Homogeneous q) (u : Site) (f : Hilbert q) :
    step hk (translate hh (width m • u) f) = translate hh u (step hk f) := by
  let P := step hk (translate hh (width m • u) f)
  let Q := translate hh u (step hk f)
  have hp := (Lp.memLp P).integrable (by norm_num)
  have hq := (Lp.memLp Q).integrable (by norm_num)
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ hp hq fun S hs _ => ?_)
  refine Tree.alignment measurable_id measurable_id hp hq (.of_forall fun N v => ?_) S hs
  change (∫ x in event (box N) v, P x ∂q.toMeasure) = ∫ x in event (box N) v, Q x ∂q.toMeasure
  unfold P Q
  rw [event_translate hh, column hk, column hk]
  let V := move (-u) (box N)
  let W := v ∘ (moveIndex (-u) (box N)).symm
  let F (x : Site → A) := f x * (K.block V ((K.support V).restrict x)).mass W
  have hm : AEStronglyMeasurable F q.toMeasure := by
    have hs := (measurable_of_finite (fun w => (K.block V w).mass W)).comp
      (Finset.measurable_restrict (X := fun _ : Site => A) (K.support V))
    exact (Lp.memLp f).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hv := shift_preserves hh (width m • u)
  refine (integral_congr_ae (g := F ∘ Reference.shift (width m • u)) ?_).trans ?_
  · filter_upwards [translate_ae hh (width m • u) f] with x hx
    have hz : Reference.shift (width m • (-u)) (Reference.shift (width m • u) x) = x := by
      funext i
      rw [Reference.shift,Reference.shift,smul_neg,add_neg_cancel_left]
    have he := columns_shift K (-u) (box N) v (Reference.shift (width m • u) x)
    rw [hz] at he
    exact congrArg₂ (· * ·) hx he.symm
  have hm' : AEStronglyMeasurable F (q.toMeasure.map (Reference.shift (width m • u))) :=
    hv.map_eq.symm ▸ hm
  exact ((integral_map hv.measurable.aemeasurable hm').symm).trans (by rw [hv.map_eq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
