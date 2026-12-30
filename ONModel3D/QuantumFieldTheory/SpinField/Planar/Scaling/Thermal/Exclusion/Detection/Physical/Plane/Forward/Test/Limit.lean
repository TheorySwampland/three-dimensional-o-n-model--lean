module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Test.Digit

/-! Pass to arbitrary observations at one fixed lattice spacing.
Almost everywhere convergence under the redraw suffices for the
ratio in every report cell, even on cells of zero weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open scoped Classical Topology

variable {μ : Measure Patch.Spin} {X U : Reading} {F : ℕ → Reading}
    {L B K Y : Set Site}

theorem reading_limit [IsFiniteMeasure μ] (hf : ∀ n, Valid (F n))
    (ht : ∀ᵐ σ ∂μ, Tendsto (fun n => F n σ) atTop (𝓝 (X σ))) :
    Tendsto (fun n => ∫ σ, F n σ ∂μ) atTop (𝓝 (∫ σ, X σ ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => (hf n).1.aestronglyMeasurable) (integrable_const _)
    (fun n => .of_forall fun σ => (Real.norm_eq_abs _).trans_le ((hf n).abs σ)) ht

theorem report_limit (L : Set Site) (hu : Valid U) (hf : ∀ n, Valid (F n))
    (ht : ∀ᵐ σ ∂replaced B K, Tendsto (fun n => F n σ) atTop (𝓝 (X σ))) :
    Tendsto (fun n => ∫ σ, report L B K U (F n) σ ∂vacuum)
      atTop (𝓝 (∫ σ, report L B K U X σ ∂vacuum)) := by
  have hw : ∀ᵐ σ ∂vacuum, ∀ᵐ τ ∂redraw K σ,
      Tendsto (fun n => F n (paste B (σ,τ))) atTop (𝓝 (X (paste B (σ,τ)))) :=
    Measure.ae_ae_of_ae_compProd
      (show ∀ᵐ z ∂jointDraw K, Tendsto (fun n => F n (paste B z)) atTop (𝓝 (X (paste B z))) from
        ae_of_ae_map (paste_measurable B).aemeasurable ht)
  refine reading_limit (fun n => report_valid L B K hu (hf n)) ?_
  filter_upwards [hw] with σ hσ
  let G := fun (Y : Reading) τ => predictOld L U (paste B (σ,τ)) * Y (paste B (σ,τ))
  have hv (n) : Valid (G (F n)) := by
    have h := (predictOld_valid L hu).mul (hf n)
    exact ⟨h.1.comp ((paste_measurable _).comp (measurable_const.prodMk measurable_id)),
      fun _ => h.2 _⟩
  have hlim := reading_limit (μ := redraw K σ) (X := G X) hv
    (hσ.mono fun τ hτ => hτ.const_mul (predictOld L U (paste B (σ,τ))))
  exact (hlim.div_const (supply L B K U σ)).const_mul (predictOld B U σ)

theorem extend_test [IsFiniteMeasure μ] (L Y : Set Site)
    (f : Reading → ℝ) {a : ℝ}
    (hc : ∀ (F : ℕ → Reading) (X : Reading), (∀ n, Valid (F n)) →
      (∀ᵐ σ ∂μ, Tendsto (fun n => F n σ) atTop (𝓝 (X σ))) →
      Tendsto (fun n => f (F n)) atTop (𝓝 (f X)))
    (he : ∀ (D : Finset Site), (D : Set Site) ⊆ Y →
      ∀ {T : Type} [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
        (g : Patch.Spin → T) (F : T → Reading), Measurable g →
        DependsOn g (D : Set Site) → (∀ i, Valid (F i)) →
        (∀ i, DependsOn (F i) L) → f (Forward.select g F) ≤ a)
    (hx : Valid X) (hd : DependsOn X (L ∪ Y)) : f X ≤ a := by
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure vacuum
  obtain ⟨G,hg,hs,ht⟩ := Bits.approximate τ μ hx hd
  refine le_of_tendsto (hc _ X (fun n => select_valid (Bits.measurable τ Y n) (hg n)) ht)
    (.of_forall fun n => ?_)
  obtain ⟨D,hD,hf⟩ := Bits.support τ Y n
  exact he D hD _ (G n) (Bits.measurable τ Y n) hf (hg n) (hs n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
