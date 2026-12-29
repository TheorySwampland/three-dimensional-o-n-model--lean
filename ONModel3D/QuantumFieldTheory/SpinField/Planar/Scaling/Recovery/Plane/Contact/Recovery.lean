module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Events
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Placement

/-! The interior inclusion for an open region needs only bounded
readings on each closed interior square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact

open Filter MeasureTheory Set Submodule Transport Critical Footprint
open UniqueCFT.Entropy.Kosaki (GermRecovery lpMeas_mono)
open scoped Topology

variable {Ξ : Type*} [mΞ : MeasurableSpace Ξ] {ρ : Measure Ξ}
    {μ : FieldLaw 2} {G : Ξ → Field 2} {D : ℕ → MeasurableSpace Ξ}
    (hG : MeasurePreserving G ρ μ.toMeasure) (hD : ∀ n, D n ≤ mΞ)

theorem close_events {L : MeasurableSpace (Field 2)}
    (hl : L ≤ visible (m := ambient) hG hD) :
    completed μ L ≤ visible (m := ambient) hG hD := by
  let _ : MeasurableSpace (Field 2) := ambient
  rintro s ⟨⟨t,ht,he⟩,hs⟩
  have ht' := visible_le hG hD t (hl _ ht)
  have hv : event μ.toMeasure ht' ∈ reached hG hD :=
    visible_reached hG hD (mem_lpMeas_indicatorConstLp (visible_le hG hD) (hl t ht) _)
  have eq : event μ.toMeasure hs = event μ.toMeasure ht' := by
    apply Lp.ext
    refine (show ⇑(event μ.toMeasure hs) =ᵐ[μ.toMeasure]
      s.indicator (fun _ => (1 : ℝ)) from indicatorConstLp_coeFn).trans ?_
    refine EventuallyEq.trans ?_ (show ⇑(event μ.toMeasure ht') =ᵐ[μ.toMeasure]
      t.indicator (fun _ => (1 : ℝ)) from indicatorConstLp_coeFn).symm
    filter_upwards [he] with ω h
    change s.indicator (fun _ => (1 : ℝ)) ω = t.indicator (fun _ => (1 : ℝ)) ω
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω,indicator_of_mem (h.mp hω)]
    have htω : ω ∉ t := fun htω => hω (h.mpr htω)
    rw [indicator_of_notMem hω,indicator_of_notMem htω]
  exact MeasurableSpace.measurableSet_generateFrom
    (show s ∈ events hG hD from ⟨hs,eq.symm ▸ hv⟩)

/-- A bound of one suffices. In particular, the same hypotheses work for
realizations obtained with norm-one multiplication operators. -/
theorem recover_interior {E : Set ℂ} (he : IsOpen E)
    (h : ∀ z δ, 0 < δ → square z δ ⊆ E →
      ∀ x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' square z δ)) 2 μ.toMeasure,
        (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) → x ∈ reached hG hD) :
    GermRecovery (embed hG) (record μ.toMeasure (J_le μ E))
      (fun n => record ρ (hD n)) := by
  apply recovery.mpr
  refine le_trans (lpMeas_mono _ ?_) (visible_reached hG hD)
  refine J_le_of_square he (close_events hG hD bot_le) ?_
  intro z δ hδ hz
  apply close_events
  let L := Separation.Boundary.germ (planeLift '' square z δ)
  let _ : MeasurableSpace (Field 2) := ambient
  have hl : L ≤ ambient :=
    (Separation.Boundary.germ_le zero_lt_one).trans (Strong.Magnetic.info_le _)
  refine visible_of_events hG hD hl fun s hs => ?_
  refine h z δ hδ hz _ (mem_lpMeas_indicatorConstLp hl hs _) ?_
  filter_upwards [show ⇑(event μ.toMeasure (hl s hs)) =ᵐ[μ.toMeasure]
    s.indicator (fun _ => (1:ℝ)) from indicatorConstLp_coeFn] with ω hw
  rw [hw]
  by_cases hω : ω ∈ s <;> simp [hω]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact
end
