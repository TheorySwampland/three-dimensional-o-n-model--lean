module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Event
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Fill

/-! Independently fill the hidden center and identify all event
probabilities of the joint inner and exterior experiment from
the weight of the corresponding physical reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Finset Reference
open Meet.Erase (inputs rows)
open UniqueCFT.Report (Law)
open Signal (Mark)
open Profile (Panel)
open scoped Classical

variable {A : Type} [Fintype A] {b : ℕ} (K : Channel b A)
    (Y : Signal.Mark → ℕ × Finset Site) (m : Fin 2 → A → ℝ)
    (w : List Signal.Mark)

open MeasureTheory ProbabilityTheory Real
open Meet.Mixing (mean)
open Meet.Mixing.Private (observe array)
open UniqueCFT.Observation (finiteLaw finiteLaw_probability integral_finiteLaw)
open scoped ProbabilityTheory ENNReal

local notation "Spin" => SpinConfiguration 2
variable (U : Sensor Spin A) (μ : ProbabilityMeasure Spin)

local notation "V" => sites K Y w
local notation "R" => Record Y w A

open UniqueCFT.Report (Reads)
variable (i : Index w)

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    (f : Index w → Spin → ℝ) (hf : ∀ j, Measurable (f j))

local notation "M" => outcome K Y w U μ
local notation "Z" => Beyond Y w A i
local notation "X" => Kernel.deterministic (f i) (hf i)
local notation "W" => externalKernel K Y w U i f hf
local notation "B" => external Y w i f

open Recovery.Layer.Band.Tree (outer extra glue extract glue_extract extra_glue extract_glue)
open Recovery.Letter (Word)
variable {a : Site} {r l n : ℕ} (e : Output Y w A i ≃ (↥(outer l n) → A))
    (p : Measure (Word A l))
    (Q : Recovery.Letter.Sensor A a r)

local notation "E" => Ring.complete e (selected (Ω := Spin) Y w i)
local notation "T" => Measure.prod M p

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem event_preimage (h : l ≤ n) (v : Word A n) (D : Set (ℝ × Z)) :
    (fun y : (Spin × R) × Word A l => (E y,f i y.1.1,B y.1)) ⁻¹' ({v} ×ˢ D) =
      event Y w i f (e.symm (extra l v)) D ×ˢ {extract h v} := by
  ext y
  change (glue l n y.2 (e (y.1.2 i)) = v ∧ (f i y.1.1,B y.1) ∈ D) ↔
    (y.1.2 i = e.symm (extra l v) ∧ (f i y.1.1,B y.1) ∈ D) ∧ y.2 = extract h v
  constructor
  · rintro ⟨hv,hd⟩
    exact ⟨⟨e.eq_symm_apply.mpr
      ((extra_glue ..).symm.trans (congrArg (extra l) hv)),hd⟩,
      (extract_glue h _ _).symm.trans (congrArg (extract h) hv)⟩
  rintro ⟨⟨hy,hd⟩,ht⟩
  rw [hy,ht,e.apply_symm_apply,glue_extract h]
  exact ⟨rfl,hd⟩

theorem joint_model {τ : Spin → Spin} (hτ : MeasurePreserving τ μ.toMeasure μ.toMeasure)
    (h : l ≤ n) (hd : ∀ j, j ≠ i →
    Disjoint (legRegion K Y (w.get i)) (legRegion K Y (w.get j)))
    (hs : ∀ v : Word A n, ∀ x, Q.weight v x =
      observe U V (singleDraw K Y w i (e.symm (extra l v))) (τ x) * p.real {extract h v}) :
    Recovery.Letter.Joint Q μ T
      (fun y => f i y.1.1) (B ∘ Prod.fst) E (fun _ => Kernel.comap X τ hτ.measurable)
        (fun _ => Kernel.comap W τ hτ.measurable) := by
  refine ⟨fun _ => inferInstance,fun _ => inferInstance,?_⟩
  intro v D hD
  have hr : Measurable (E) :=
    Ring.complete_measurable e (by
      rintro s ⟨u,_,rfl⟩
      exact measurable_selected (Ω := Spin) Y w i (Set.Finite.measurableSet (Set.toFinite u)))
  have hm : Measurable (fun y : (Spin × R) × Word A l => (E y,f i y.1.1,B y.1)) :=
    hr.prodMk (((hf i).comp measurable_fst.fst).prodMk
      ((external_measurable (A := A) Y w i f hf).comp measurable_fst))
  change (Measure.map (fun y : (Spin × R) × Word A l => (E y,f i y.1.1,B y.1)) T).real
    ({v} ×ˢ D) = _
  rw [map_measureReal_apply hm ((measurableSet_singleton _).prod hD),event_preimage Y w i f e h,
    measureReal_prod_prod,event_law K Y w U μ i f hf hd hD,← integral_mul_const]
  let G := observe U V (singleDraw K Y w i (e.symm (extra l v)))
  have hG : Measurable G := Finset.measurable_sum _ fun u _ =>
    (Meet.Mixing.Private.measurable U V u).mul measurable_const
  have hW : Measurable fun x => ((X ×ₖ W) x).real D :=
    ((X ×ₖ W).measurable_coe hD).ennreal_toReal
  have ht := integral_map hτ.aemeasurable
    (((hG.mul hW).mul_const (p.real {extract h v})).aestronglyMeasurable)
  rw [hτ.map_eq] at ht
  refine ht.trans (integral_congr_ae (.of_forall fun x => ?_))
  simp only [Pi.mul_apply]
  rw [hs,Kernel.prod_apply,Kernel.prod_apply,Kernel.comap_apply,Kernel.comap_apply]
  exact mul_right_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
