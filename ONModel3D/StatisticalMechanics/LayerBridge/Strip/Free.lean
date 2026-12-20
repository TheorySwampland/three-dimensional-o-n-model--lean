module

public import ONModel3D.StatisticalMechanics.LayerBridge.Strip.Induced

/-! Restriction of the independent angles to an injective chart and
normalization of the induced free law, os/vector/bridge.md, lines 21–34
and 50–59. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip

open MeasureTheory PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

variable {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {D : Finset Site}

lemma integral_chart (hp : Set.InjOn p (D : Set Site)) (F : C(↥D → Circle, ℝ)) :
    (∫ z : T → Circle, F (fun x => z (p x.val)) ∂XY.product T) =
      ∫ u, F u ∂XY.product (↥D) := by
  classical
  let j := patchEmbedding p D hp
  let J := {t : T // t ∉ Set.range j}
  let e : ↥D ⊕ J ≃ T :=
    (Equiv.sumCongr (Equiv.ofInjective j j.injective) (Equiv.refl J)).trans
      (Equiv.sumCompl (· ∈ Set.range j))
  let m : ((↥D → Circle) × (J → Circle)) ≃ᵐ (T → Circle) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Circle)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ => Circle) e)
  have hm : MeasurePreserving m ((XY.product (↥D)).prod (XY.product J)) (XY.product T) :=
    (measurePreserving_piCongrLeft (fun _ => XY.uniform) e).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : ↥D ⊕ J => XY.uniform))
  have hleft (v : (↥D → Circle) × (J → Circle)) :
      (fun i : ↥D => m v (p i.val)) = v.1 := by
    funext i
    change m v (e (.inl i)) = _
    unfold m
    rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piCongrLeft_apply_apply]
    rfl
  rw [← hm.integral_comp' (fun z => F (fun x => z (p x.val)))]
  simp only [hleft]
  rw [← integral_map measurable_fst.aemeasurable F.continuous.aestronglyMeasurable,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem induced_average [DecidableEq T] {N : ℕ+}
    (hp : Set.InjOn p (neighborhood D : Set Site)) (i j : Fin N) (β : ℝ) (ρ : T → ℝ)
    (U : Activation.Record i j) (he : ∀ x ∈ D, Amplitude.length U x = ρ (p x))
    (F : C(↥D → Circle, ℝ)) :
    let W := Twist.graphWeight Prod.fst (torusTarget p) (induced β p ρ D)
    (∫ z : T → Circle, F (fun x => z (p x.val)) * W z ∂XY.product T) /
      (∫ z, W z ∂XY.product T) =
        ∫ u, F u * (Separation.freeAngles i j β D).density U u ∂XY.product (↥D) := by
  intro W
  have h : Set.InjOn p (D : Set Site) := hp.mono (subset_neighborhood D)
  let w : C(↥D → Circle, ℝ) := ⟨Separation.freeWeight β D (Amplitude.length U),
    XY.continuous_angleWeight _ _ _⟩
  have hw (z : T → Circle) : W z = w (fun x => z (p x.val)) := by
    unfold W
    rw [induced_weight hp, ← Separation.freeWeight_congr β (τ := fun x => ρ (p x)) he]
    rfl
  have hnum := integral_chart h (F * w)
  simp only [ContinuousMap.mul_apply] at hnum
  simp_rw [hw]
  rw [hnum, integral_chart h w, Separation.integral_freeAngles]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Strip
end
