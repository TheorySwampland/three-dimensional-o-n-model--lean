module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! The finite-column identities give equivariance of the real
posterior, all finite cube projections, and every individual layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)

theorem integral_event (g : Γ) (n : ℕ) (v : ↥(box n) → A) (f : Hilbert q) :
    (∫ x in event (box n) v, U.operator g f x ∂q.toMeasure) =
      ∫ x in event (box n) (U.pattern g n v), f x ∂q.toMeasure := by
  have hm := U.preserves g⁻¹
  have hi := setIntegral_map (μ := q.toMeasure) (measurable_event (box n) v)
    (f := ⇑(U.operator g f)) (by rw [hm.map_eq]; exact (Lp.memLp _).aestronglyMeasurable)
    hm.measurable.aemeasurable
  rw [hm.map_eq,U.event_inv] at hi
  refine hi.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  refine (hm.quasiMeasurePreserving.ae_eq_comp (U.operator_ae g f)).trans ?_
  exact .of_forall fun x => congrArg f (U.act_inv g x)

theorem operator_expand (g : Γ) (n : ℕ) (a : (↥(box n) → A) → ℝ) :
    U.operator g ((Hilbert.tests q).expand (box n) a) =
      (Hilbert.tests q).expand (box n) (a ∘ U.pattern g n) := by
  apply Lp.ext
  exact (U.operator_ae g _).trans
    (((U.preserves g).quasiMeasurePreserving.ae_eq_comp
      (Terminal.evaluate_word q (box n) a)).trans (Terminal.evaluate_word q (box n) (a ∘ U.pattern g n)).symm)

theorem operator_unit (g : Γ) : U.operator g (Hilbert.tests q).one = (Hilbert.tests q).one := by
  have hc : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    simpa only [Set.indicator_univ] using!
      @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
        MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)
  apply Lp.ext
  exact (U.operator_ae g _).trans
    (((U.preserves g).quasiMeasurePreserving.ae_eq_comp hc).trans hc.symm)

variable [Nonempty A] (hk : K.push q = q)

theorem operator_mean (g : Γ) (f : Hilbert q) :
    (source hk).law (U.operator g f) = (source hk).law f := by
  rw [law_integral,law_integral]
  refine (integral_congr_ae (U.operator_ae g f)).trans ?_
  have hm := U.preserves g
  have hf : AEStronglyMeasurable (⇑f) (q.toMeasure.map (U.act g)) := by
    rw [hm.map_eq]
    exact (Lp.memLp f).aestronglyMeasurable
  exact (integral_map hm.measurable.aemeasurable hf).symm.trans (by rw [hm.map_eq])

theorem operator_step (g : Γ) (f : Hilbert q) :
    step hk (U.operator g f) = U.operator g (step hk f) := by
  let P := step hk (U.operator g f)
  let Q := U.operator g (step hk f)
  have hp := (Lp.memLp P).integrable (by norm_num)
  have hq := (Lp.memLp Q).integrable (by norm_num)
  refine Lp.ext (Integrable.ae_eq_of_forall_setIntegral_eq _ _ hp hq fun S hs _ => ?_)
  refine Recovery.Layer.Band.Tree.alignment measurable_id measurable_id hp hq
    (.of_forall fun n v => ?_) S hs
  change (∫ x in event (box n) v, P x ∂q.toMeasure) = ∫ x in event (box n) v, Q x ∂q.toMeasure
  unfold P Q
  rw [U.integral_event,column hk,column hk]
  let V := box n
  let W := U.pattern g n v
  let F (x : Site → A) := f x * (K.block V ((K.support V).restrict x)).mass W
  have hm : AEStronglyMeasurable F q.toMeasure := by
    have hs := (measurable_of_finite (fun w => (K.block V w).mass W)).comp
      (Finset.measurable_restrict (X := fun _ : Site => A) (K.support V))
    exact (Lp.memLp f).aestronglyMeasurable.mul hs.aestronglyMeasurable
  have hv := U.preserves g
  refine (integral_congr_ae (g := F ∘ U.act g) ?_).trans ?_
  · filter_upwards [U.operator_ae g f] with x hx
    exact congrArg₂ (· * ·) hx (U.columns g n v x).symm
  have hm' : AEStronglyMeasurable F (q.toMeasure.map (U.act g)) := hv.map_eq.symm ▸ hm
  exact ((integral_map hv.measurable.aemeasurable hm').symm).trans (by rw [hv.map_eq])

theorem operator_box (g : Γ) (n : ℕ) (f : Hilbert q) :
    (source hk).localize (box n) (U.operator g f) =
      U.operator g ((source hk).localize (box n) f) := by
  let F := (source hk).localize (box n) f
  have he (v : ↥(box n) → A) : (source hk).average (box n) v (U.operator g f) =
      (source hk).average (box n) v (U.operator g F) := by
    apply mul_left_cancel₀ ((source hk).positive _ _).ne'
    rw [← Terminal.integral_average hk,← Terminal.integral_average hk,U.integral_event,
      U.integral_event,Terminal.integral_average hk,Terminal.integral_average hk]
    unfold F
    rw [Sample.localize_apply,Sample.projection,Sample.average_expand _ (Subset.refl _)]
    rfl
  calc
    _ = (source hk).localize (box n) (U.operator g F) := by
      simp only [Sample.localize_apply,Sample.projection,he]
    _ = U.operator g F := by
      unfold F
      rw [Sample.localize_apply _ _ f,Sample.projection,U.operator_expand]
      exact (source hk).localize_expand (Subset.refl _) _

theorem operator_localize (g : Γ) (n : ℕ) (f : Hilbert q) :
    (source hk).localize (cubes.box n) (U.operator g f) =
      U.operator g ((source hk).localize (cubes.box n) f) := by
  cases n with
  | succ n => exact U.operator_box hk g n f
  | zero =>
    have he : ∑ x, (Hilbert.tests q).word ∅ x = (Hilbert.tests q).one := by
      simpa only [cut_one] using partition ∅ (Hilbert.tests q).one
    simp only [cubes.start,Sample.localize_apply,Sample.projection,Tests.expand,
      Sample.average_empty,← smul_sum,he,U.operator_mean hk,map_smul,U.operator_unit]

theorem operator_slice (g : Γ) (n : ℕ) (f : Hilbert q) :
    (source hk).slice cubes n (U.operator g f) =
      U.operator g ((source hk).slice cubes n f) := by
  cases n with
  | zero => exact U.operator_localize hk g 0 f
  | succ n =>
    simp only [Sample.slice,_root_.sub_apply,U.operator_localize hk,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic
end
