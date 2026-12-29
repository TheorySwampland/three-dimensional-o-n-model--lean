module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Pin

/-! Restricting a product of independent circle spins along an
injective index map preserves the product law and the pinning. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure

open MeasureTheory Finset StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge.Twist (pinned fixAngles continuous_fixAngles)

variable {I T : Type} [Fintype I] [Fintype T] {k : I → T}

private theorem restrict_preserving (hk : Function.Injective k) :
    MeasurePreserving (fun z : T → Circle => z ∘ k) (XY.product T) (XY.product I) := by
  classical
  let p : T → Prop := fun t => t ∈ Set.range k
  let _ : DecidablePred p := Classical.decPred p
  let _ : Fintype (Subtype p) := Subtype.fintype p
  let _ : Fintype {t // ¬ p t} := Subtype.fintype (fun t => ¬ p t)
  let e : I ≃ Subtype p := Equiv.ofInjective k hk
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : T => Circle) p
  let R := MeasurableEquiv.piCongrLeft (fun _ : I => Circle) e.symm
  have hS : MeasurePreserving S (XY.product T)
      ((XY.product (Subtype p)).prod (XY.product {t // ¬ p t})) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : T => XY.uniform) p
  have hF : MeasurePreserving Prod.fst
      ((XY.product (Subtype p)).prod (XY.product {t // ¬ p t})) (XY.product (Subtype p)) :=
    measurePreserving_fst
  have hR : MeasurePreserving R (XY.product (Subtype p)) (XY.product I) :=
    measurePreserving_piCongrLeft (fun _ : I => XY.uniform) e.symm
  have he (z : T → Circle) (i : I) : R (S z).1 i = z (k i) := by
    calc
      _ = (S z).1 (e i) := by
        simpa only [Equiv.symm_apply_apply] using
          (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => Circle) e.symm (S z).1 (e i))
      _ = _ := rfl
  have hcomp : (fun z : T → Circle => z ∘ k) = R ∘ (Prod.fst ∘ S) :=
    funext fun z => funext fun i => (he z i).symm
  rw [hcomp]
  exact hR.comp (hF.comp hS)

theorem restrict_integral (hk : Function.Injective k) {W : (I → Circle) → ℝ}
    (hW : Continuous W) :
    (∫ z, W (z ∘ k) ∂XY.product T) = ∫ z, W z ∂XY.product I := by
  have hp := restrict_preserving hk
  rw [← hp.map_eq, integral_map hp.aemeasurable hW.aestronglyMeasurable]

theorem restrict_pin [DecidableEq I] [DecidableEq T] (hk : Function.Injective k)
    {W : (I → Circle) → ℝ} (hW : Continuous W) (S : Finset I) (z : T → Circle) :
    pinned (S.image k) (fun a => W (a ∘ k)) z = pinned S W (z ∘ k) := by
  have he (a : T → Circle) :
      fixAngles (S.image k) z a ∘ k = fixAngles S (z ∘ k) (a ∘ k) := by
    funext i
    have hi : k i ∈ S.image k ↔ i ∈ S := by
      constructor
      · intro h
        obtain ⟨j,hj,hji⟩ := mem_image.mp h
        exact hk hji ▸ hj
      · exact mem_image_of_mem k
    simp only [Function.comp_apply,fixAngles,hi]
  simp only [pinned,he]
  exact restrict_integral hk (continuous_curry _ (hW.comp (continuous_fixAngles S)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure
