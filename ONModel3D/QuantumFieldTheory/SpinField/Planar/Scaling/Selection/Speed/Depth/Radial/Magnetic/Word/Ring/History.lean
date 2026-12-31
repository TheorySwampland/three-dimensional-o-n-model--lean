module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Partition

/-! Read a terminal report and the full initial history in a
single sum. The observation used by the exchange inequality is
then a deterministic restriction of this finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open Recovery.Layer.Band.Tree (combine extract extra glue extract_glue extra_glue glue_extract
  outer group)
open Recovery.Letter (Word)
open Meet.Separation (Outside transition)
open UniqueCFT.Report (Law)
open Critical Finset
open scoped Classical

variable {A H : Type} [Fintype A] [Fintype H] {p n N : ℕ}

open Recovery.Layer.Band (observed)
open Recovery.Layer.Band.Tree (word pair root word_measurable)
open Meet.Separation (origin history remote measurable_history measurable_remote)
open MeasureTheory ProbabilityTheory
variable [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    {r k : ℕ} (K : Site → Word H r → Law A) (q : Measure (Site → H))

theorem mapped {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype Y] [MeasurableSingletonClass Y] (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → Y} (hf : Measurable f) (g : Y → ℝ) :
    ∑ y, (μ.map f).real {y} * g y = ∫ x, g (f x) ∂μ := by
  rw [← integral_map hf.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  simp only [smul_eq_mul]

variable [IsProbabilityMeasure q]

theorem history_sum (hn : n ≤ N) (F : Word (Word H r) N → Word A n → ℝ) :
    (∫ x, F (history r N x.1) (word n Prod.snd x) ∂pair K q) =
      ∑ w, origin q w * ∑ y, (transition K (extract hn w)).mass y * F w y := by
  let f := fun x : (Site → H) × (Site → A) => (history r N x.1,word n Prod.snd x)
  have hf : Measurable f := ((measurable_history _ _).comp measurable_fst).prodMk
    (word_measurable _ measurable_snd)
  rw [← mapped (pair K q) hf (fun t => F t.1 t.2),Fintype.sum_prod_type]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_measureReal_apply hf (measurableSet_singleton _),← mul_assoc]
  have he : f ⁻¹' {(w,y)} = {x | history r N x.1 = w ∧ word n Prod.snd x = y} := by
    ext; simp [f]
  rw [he,Meet.Separation.joint_mass K q hn]

abbrev Panel (A H : Type) (r k n N : ℕ) :=
  Word A n × Word H k × Word A n × Outside (Word H r) n N

def distribution (k n N : ℕ) (p : Panel A H r k n N) :=
  (observed (pair K q) (word k Prod.fst) (remote r n N) (word n Prod.snd)).real {p}

theorem panel_sum (hp : p ≤ n) (hn : n ≤ N) (hk : k ≤ combine p r)
    (F : Panel A H r k n N → ℝ) :
    ∑ t, distribution K q k n N t * F t =
      ∑ w, origin q w * ∑ y, (transition K (extract hn w)).mass y *
        F (y,root hk (extract (hp.trans hn) w),y,extra n w) := by
  have he := mapped (pair K q) ((word_measurable n measurable_snd).prodMk
    ((word_measurable k measurable_fst).prodMk (measurable_remote r n N))) F
  refine he.trans ?_
  rw [← history_sum K q hn (fun w y =>
    F (y,root hk (extract (hp.trans hn) w),y,extra n w))]
  exact integral_congr_ae (.of_forall fun t => congrArg
    (fun x => F (word n Prod.snd t,x,remote r n N t))
    (congrFun (Meet.Separation.near_root (H := H) (A := A) (hp.trans hn) hk) t).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
