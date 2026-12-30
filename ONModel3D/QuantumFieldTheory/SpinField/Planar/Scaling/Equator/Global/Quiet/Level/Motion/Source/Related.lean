module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Source.Turn
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A correspondence of functions of the punctured record passes to
limits. Normalize the centre and scale of a circle before comparing the
two readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk

open Critical Critical.Interaction Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space project future past halfSpace recordSpace)
open Planar.Recovery.Plane.Footprint (planeLift)
open scoped Topology
open Selection.Letter.Packet.Field.Annulus (moveEquiv)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Planar.Recovery.Strong.Magnetic (Window record)

theorem Change.Pairs.limit {Q : FieldLaw 2} {D : Set (Point 2)} {R : Change Q D}
    {X Y : ℕ → Lp ℂ 2 Q.toMeasure} {x y : Lp ℂ 2 Q.toMeasure}
    (h : ∀ n, R.Pairs (X n) (Y n)) (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    R.Pairs x y := by
  obtain ⟨a,ha,ax⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  obtain ⟨b,hb,by'⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hy.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  choose f hf h₁ h₂ using fun n => h (a (b n))
  refine ⟨fun z => limUnder atTop (fun i => f i z),
    (StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable,?_,?_⟩
  · filter_upwards [ax,ae_all_iff.mpr h₁] with z hz he
    exact (Tendsto.limUnder_eq ((hz.comp hb.tendsto_atTop).congr fun i => he i)).symm
  · filter_upwards [by',ae_all_iff.mpr h₂] with z hz he
    exact (Tendsto.limUnder_eq (hz.congr fun i => he i)).symm

variable {Q : FieldLaw 2} {Δ s : ℝ}
    (hd : Scales Q Δ) (hc : Stress.ConformalLaw Q Δ)
    (hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q)
    (w : ℂ) (hs : 0 < s)

def recenter (Δ : ℝ) (w : ℂ) (hs : 0 < s) (ω : Field 2) : Field 2 :=
  (moveEquiv (planeLift w)).symm ((scaleField Δ hs).symm ω)

def pullCircle : Lp ℂ 2 Q.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 Q.toMeasure :=
  (scale_keeps hd hs).symm.lift.comp (shiftKeeps hc w).symm.lift

theorem pullCircle_ae {X : Lp ℂ 2 Q.toMeasure} {f : Field 2 → ℂ} (hX : ⇑X =ᵐ[Q.toMeasure] f) :
    ⇑(pullCircle hd hc w hs X) =ᵐ[Q.toMeasure] f ∘ recenter Δ w hs :=
  ((scale_keeps hd hs).symm.lift_ae _).trans
    ((scale_keeps hd hs).symm.preserving.quasiMeasurePreserving.ae_eq_comp
      (((shiftKeeps hc w).symm.lift_ae _).trans
        ((shiftKeeps hc w).symm.preserving.quasiMeasurePreserving.ae_eq_comp hX)))

theorem pullCircle_project (X : Lp ℂ 2 Q.toMeasure) :
    (similarity hd hc w hs).symm (project Q X) = project Q (pullCircle hd hc w hs X) := by
  rw [similarity_symm,Keeps.act_project,Keeps.act_project]
  rfl

def Related (X Y : Lp ℝ 2 Q.toMeasure) : Prop :=
  (kelvinChange hc hm).Pairs (pullCircle hd hc w hs (complexVector X))
    (pullCircle hd hc w hs (complexVector Y))

variable {hd hc hm w hs} {X Y : Lp ℝ 2 Q.toMeasure}

theorem Related.limit {F G : ℕ → Lp ℝ 2 Q.toMeasure} (h : ∀ n, Related hd hc hm w hs (F n) (G n))
    (hf : Tendsto F atTop (𝓝 X)) (hg : Tendsto G atTop (𝓝 Y)) :
    Related hd hc hm w hs X Y := by
  have hu : Continuous (fun u : Lp ℝ 2 Q.toMeasure => pullCircle hd hc w hs (complexVector u)) :=
    (pullCircle hd hc w hs).continuous.comp (Complex.ofRealCLM.compLpL 2 Q.toMeasure).continuous
  exact Change.Pairs.limit h (hu.continuousAt.tendsto.comp hf) (hu.continuousAt.tendsto.comp hg)

private theorem pullCircle_comp {f : ℝ → ℂ} {Z : Lp ℂ 2 Q.toMeasure}
    (hZ : ⇑Z =ᵐ[Q.toMeasure] f ∘ X) :
    (fun t : ℂ => f t.re) ∘ ⇑(pullCircle hd hc w hs (complexVector X)) =ᵐ[Q.toMeasure]
      ⇑(pullCircle hd hc w hs Z) := by
  have hx : ⇑(complexVector X) =ᵐ[Q.toMeasure] fun ω => (X ω : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp' X
  filter_upwards [pullCircle_ae hd hc w hs hx,pullCircle_ae hd hc w hs hZ] with z h₁ h₂
  rw [Function.comp_apply,h₁,h₂]
  rfl

theorem Related.project (h : Related hd hc hm w hs X Y) {f : ℝ → ℂ} (hf : Measurable f)
    {U V : Lp ℂ 2 Q.toMeasure}
    (hu : ⇑U =ᵐ[Q.toMeasure] f ∘ X) (hv : ⇑V =ᵐ[Q.toMeasure] f ∘ Y) :
    lawCircle hd hc hm w hs (project Q U) = project Q V := by
  have h' := (Change.Pairs.comp h (f := fun z => f z.re)
    (hf.comp Complex.continuous_re.measurable)).congr
    (pullCircle_comp hu) (pullCircle_comp hv)
  change similarity hd hc w hs ((kelvinChange hc hm).act
    ((similarity hd hc w hs).symm (Planar.Recovery.Plane.project Q U))) = _
  rw [pullCircle_project,h'.project,← pullCircle_project hd hc w hs,
    LinearIsometryEquiv.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
