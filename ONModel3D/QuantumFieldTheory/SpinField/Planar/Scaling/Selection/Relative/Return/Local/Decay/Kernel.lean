module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Coordinates

/-! The actual readings identify the kernel of the full low band.
On this kernel a local high-energy bound controls the whole orbit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer)
open Letter.Packet.Field.Annulus (fraction High)
open LocalTest (regular)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}

theorem readings_absolute (he : Outer v) {α : ℝ} (ha : 3 < α)
    (h : ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ t n : ℕ, ∀ f : (↥(box n) → A) → ℝ,
      High v.system (v.cylinder f) →
      let y := (Hilbert.tests v.q).expand (box n) f
      lpNorm ((step v.fixed ^ t) y) p v.q.toMeasure ≤
        C * (((fraction m).val ^ α)^t * (Orbit.weight 4 n * lpNorm y p v.q.toMeasure)))
    {x : regular v.fixed} (hx : readings he x = 0) :
    Absolute (fun t : ℕ => ((scaledReverse v.estimates)^t) x) := by
  refine absolute_of_cylinder_moments v.estimates (readings he) (readings_controlled he)
    ha (one_lt_two.trans v.wide) ?_ hx
  intro p hp
  obtain ⟨C,hC,hb⟩ := h p hp
  refine ⟨C,hC,?_⟩
  rintro t n z hz ⟨f,hf⟩
  rw [reverse_power_val,hf]
  exact hb t n f (readings_high he hf hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
