module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Approximation

/-! Simultaneous recovery on the diagonal and under independent sampling.
Both coordinates have the same marginal under each law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open MeasureTheory Filter Set Transport
open Separation.Transfer (Square)
open scoped Topology

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ}

abbrev diag (ρ : Measure Ξ) := ρ.map (fun ξ => (ξ,ξ))
abbrev both (ρ : Measure Ξ) := ρ.prod ρ + diag ρ

theorem fst_map : MeasurePreserving Prod.fst (diag ρ) ρ := by
  have hm : Measurable (fun ξ : Ξ => (ξ,ξ)) := measurable_id.prodMk measurable_id
  refine ⟨measurable_fst,?_⟩
  rw [diag,Measure.map_map measurable_fst hm]
  exact Measure.map_id

theorem snd_map : MeasurePreserving Prod.snd (diag ρ) ρ := by
  have hm : Measurable (fun ξ : Ξ => (ξ,ξ)) := measurable_id.prodMk measurable_id
  refine ⟨measurable_snd,?_⟩
  rw [diag,Measure.map_map measurable_snd hm]
  exact Measure.map_id

private theorem sample_integral {τ : Measure (Ξ × Ξ)} {p : Ξ × Ξ → Ξ}
    (h : MeasurePreserving p τ ρ) {X : Ξ → ℝ} (hx : Integrable X ρ) :
    (∫ q, X (p q) ∂τ) = ∫ ξ, X ξ ∂ρ := by
  rw [← h.map_eq] at hx ⊢
  exact (integral_map h.measurable.aemeasurable hx.aestronglyMeasurable).symm

theorem mixed_identity {p : Ξ × Ξ → Ξ}
    (h : MeasurePreserving p (ρ.prod ρ) ρ) (h' : MeasurePreserving p (diag ρ) ρ)
    {X : Ξ → ℝ} (hx : Integrable X ρ) :
    (∫ q, X (p q) ∂both ρ) = (∫ ξ, X ξ ∂ρ) + ∫ ξ, X ξ ∂ρ := by
  have h₁ : Integrable (fun q => X (p q)) (ρ.prod ρ) := h.integrable_comp_of_integrable hx
  have h₂ : Integrable (fun q => X (p q)) (diag ρ) := h'.integrable_comp_of_integrable hx
  rw [both,integral_add_measure h₁ h₂,sample_integral h hx,sample_integral h' hx]

theorem mixed_square {p : Ξ × Ξ → Ξ}
    (h : MeasurePreserving p (ρ.prod ρ) ρ) (h' : MeasurePreserving p (diag ρ) ρ)
    {W : ℕ → Ξ → ℝ} {X : Ξ → ℝ} (hc : Square ρ W X) :
    Tendsto (fun n => ∫ q, (W n (p q) - X (p q))^2 ∂both ρ) atTop (𝓝 0) := by
  have ht := hc.limit.add hc.limit
  rw [zero_add] at ht
  exact ht.congr fun n => (mixed_identity h h' ((hc.varying n).sub hc.fixed).integrable_sq).symm

theorem mixed_event [IsProbabilityMeasure ρ] {p : Ξ × Ξ → Ξ}
    (h : MeasurePreserving p (ρ.prod ρ) ρ) (h' : MeasurePreserving p (diag ρ) ρ)
    {D : ℕ → MeasurableSpace (Ξ × Ξ)} (hd : ∀ n, D n ≤ mΞ.prod mΞ)
    {s : Set Ξ} (hs : MeasurableSet s)
    {W : ℕ → Ξ → ℝ} (hw : ∀ n, Measurable[D n] (W n ∘ p))
    (hW : ∀ n ξ, W n ξ ∈ Icc (0:ℝ) 1)
    (hc : Square ρ W (s.indicator (fun _ => (1:ℝ)))) :
    MeasurableSet[visible (MeasurePreserving.id (both ρ)) hd] (p ⁻¹' s) := by
  have hs' := hs.preimage h.measurable
  refine MeasurableSpace.measurableSet_generateFrom
    (show p ⁻¹' s ∈ events (MeasurePreserving.id (both ρ)) hd from ⟨hs',?_⟩)
  let w (n : ℕ) := W n ∘ p
  have hm n : MemLp (w n) 2 (both ρ) :=
    Block.Joint.unit_memLp ((hw n).mono (hd n) le_rfl) (fun q => hW n (p q))
  let X := s.indicator (fun _ => (1:ℝ)) ∘ p
  have hx : ⇑(event (both ρ) hs') =ᵐ[both ρ] X := by
    refine (show ⇑(event (both ρ) hs') =ᵐ[both ρ]
      (p ⁻¹' s).indicator (fun _ => (1:ℝ)) from indicatorConstLp_coeFn).trans ?_
    exact Eventually.of_forall fun q => by
      by_cases hq : p q ∈ s <;> simp [X,hq]
  refine ⟨fun n => (hm n).toLp (w n),?_,?_⟩
  · intro n
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨_,(hw n).stronglyMeasurable,(hm n).coeFn_toLp⟩
  exact (Transport.tendsto_iff (fun n => (hm n).coeFn_toLp)
    (embedded (MeasurePreserving.id (both ρ)) hx)).mpr
      ⟨(Lp.memLp _).ae_eq hx,hm,mixed_square h h' hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
