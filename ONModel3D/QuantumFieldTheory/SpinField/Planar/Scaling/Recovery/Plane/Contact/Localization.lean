module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Weak
public import UniqueCFT.Entropy.Kosaki.GermSigma

/-! Fixed exterior approximations suffice to localize weak limits
for a moving sequence of discrete records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_mono lpMeas_iInf)
open scoped RealInnerProductSpace Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [m : MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {D : ℕ → ℕ → MeasurableSpace Ω} {J : ℕ → MeasurableSpace (Field 2)}
    {ι : Type*} {l : Filter ι} [l.NeBot] {k : ι → ℕ} {A : ι → MeasurableSpace Ω}
    {C : ℝ} {f : ι → Lp ℝ 2 ρ} {y : Lp ℝ 2 μ.toMeasure}

theorem Realization.localize (r : Realization ρ ν μ π G F)
    (h : ∀ j, Transports ρ ν μ π G (D j) (J j)) (hj : Antitone J)
    (hk : Tendsto k l atTop) (ha : ∀ j, ∀ᶠ i in l, A i ≤ D j (k i))
    (hb : ∀ᶠ i in l, ‖f i‖ ≤ C)
    (hf : ∀ᶠ i in l, f i ∈ lpMeas ℝ ℝ ((A i).comap (π (k i))) 2 ρ)
    (hw : ∀ x : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => ⟪embed r.field x, f i⟫) l (𝓝 ⟪x, y⟫)) :
    y ∈ lpMeas ℝ ℝ (⨅ j, J j) 2 μ.toMeasure := by
  rw [lpMeas_iInf μ.toMeasure (fun j => (h j).limit) hj]
  refine (Submodule.mem_iInf _).mpr fun j => ?_
  refine Contact.weak (P := record μ.toMeasure (h j).limit)
    (Q := fun n => record ρ (pulled_le (r.mesh n) ((h j).le n)))
    (r.germ_limit (J := ⟨J j,(h j).limit⟩) (h j)) hk hb ?_ hw
  filter_upwards [ha j,hf] with i hi hf'
  exact lpMeas_mono ρ (MeasurableSpace.comap_mono hi) hf'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
