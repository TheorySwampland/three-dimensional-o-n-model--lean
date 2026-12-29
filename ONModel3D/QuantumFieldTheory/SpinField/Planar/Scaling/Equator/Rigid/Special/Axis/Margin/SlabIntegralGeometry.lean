module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
import Mathlib.MeasureTheory.Integral.Prod

/-! Regroup the two physical events into their time and spatial coordinates. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory QFTInfra.Foundation
open Critical.Rotation (Plane)
open scoped ContDiff

private def interchange : (ℝ × (Plane × Plane)) ≃ᵐ Plane × (ℝ × Plane) :=
  MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Plane)).trans MeasurableEquiv.prodAssoc)

private theorem interchange_preserving : MeasurePreserving interchange volume volume := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : ℝ × Plane ≃ᵐ Plane × ℝ) volume volume :=
    Measure.measurePreserving_swap
  exact volume_preserving_prodAssoc.comp
    ((hswap.prod (MeasurePreserving.id volume)).comp (volume_preserving_prodAssoc.symm _))

private def regroup : ((ℝ × ℝ) × (Plane × Plane)) ≃ᵐ Turn.Event × Turn.Event :=
  MeasurableEquiv.prodAssoc.trans
    (((MeasurableEquiv.refl ℝ).prodCongr interchange).trans MeasurableEquiv.prodAssoc.symm)

private theorem regroup_preserving : MeasurePreserving regroup volume volume :=
  (volume_preserving_prodAssoc.symm _).comp
    (((MeasurePreserving.id volume).prod interchange_preserving).comp volume_preserving_prodAssoc)

private def physicalPair : ((ℝ × ℝ) × (Plane × Plane)) ≃ᵐ Point 2 × Point 2 :=
  let e := Reading.event.toHomeomorph.toMeasurableEquiv.symm
  regroup.trans (e.prodCongr e)

private theorem physicalPair_preserving : MeasurePreserving physicalPair volume volume := by
  have he := Reading.event_preserving.symm Reading.event.toHomeomorph.toMeasurableEquiv
  exact (he.prod he).comp regroup_preserving

private theorem event_time_vector (s : ℝ) :
    Reading.event (Pi.single 0 s) = (s, 0) := by
  rw [Reading.event_apply]
  refine Prod.ext (by simp) ?_
  ext i
  simp [Boundary.tail]

private theorem event_shift_symm (t s : ℝ) (y : Plane) :
    Reading.event (Reading.event.symm (t,y) - Pi.single 0 s) = (t-s,y) := by
  rw [map_sub, Reading.event.apply_symm_apply, event_time_vector]
  exact Prod.ext rfl (sub_zero y)

theorem slab_integral_group (K : Point 2 → Point 2 → ℝ) {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (n m : ℕ) (s : ℝ) :
    let F (x : Point 2 × Point 2) :=
      K x.1 x.2 * slabTest n hf hfc x.1 * slabTest m hg hgc (x.2 - Pi.single 0 s)
    let G (u : (ℝ × ℝ) × (Plane × Plane)) :=
      (slabTime n u.1.1 * slabTime m (u.1.2 - s)) *
        (K (Reading.event.symm (u.1.1,u.2.1)) (Reading.event.symm (u.1.2,u.2.2)) * f u.2.1 * g u.2.2)
    Integrable F → Integrable G ∧ (∫ x, F x) = ∫ u, G u := by
  intro F G hi
  have hFG : F ∘ physicalPair = G := by
    funext u
    change K (Reading.event.symm (u.1.1,u.2.1)) (Reading.event.symm (u.1.2,u.2.2)) *
      Reading.test (slab_smooth n hf) (slab_compact n hfc) (Reading.event.symm (u.1.1,u.2.1)) *
      Reading.test (slab_smooth m hg) (slab_compact m hgc)
        (Reading.event.symm (u.1.2,u.2.2) - Pi.single 0 s) = _
    rw [Reading.test_apply, Reading.test_apply, Reading.event.apply_symm_apply, event_shift_symm]
    dsimp only [slab, G]
    ac_rfl
  have hm := physicalPair_preserving
  exact ⟨hFG ▸ (hm.integrable_comp_emb physicalPair.measurableEmbedding).mpr hi,
    (hm.integral_comp physicalPair.measurableEmbedding F).symm.trans
      (congrArg (fun H => ∫ u, H u) hFG)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
end
