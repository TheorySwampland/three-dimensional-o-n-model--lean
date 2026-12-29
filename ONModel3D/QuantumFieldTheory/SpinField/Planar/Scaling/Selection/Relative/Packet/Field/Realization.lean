module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Fixed

/-! The common stationary table is realized on the conformal
field itself. One representative is measurable on a strict subcell
and has a uniform positive lower bound on the entire sample space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {m : ℕ} {Δ a : ℝ} {K : Channel (width m) A}
    {q : Letters A} {T : Table A} {U W : Reader A}

structure Realizes (μ : FieldLaw 2) (Δ : ℝ) (K : Channel (width m) A)
    (q : Letters A) (W : Reader A) (a : ℝ) : Prop where
  room : 0 < a
  narrow : a < 1/2
  margin : Margin K a
  inside : Inside W a
  positive : ∃ κ > (0:ℝ), ∀ ω b, κ ≤ (W.law ω).mass b
  fixed : ∀ᵐ ω ∂μ.toMeasure, W.law ω = (Sensor.step Δ K W).law ω
  draw : W.sensor.draw μ = q

theorem realize (hμ : ConformalLaw μ Δ) (hc : Meet.Mixing.Interior K)
    (ht : Stationary K T q) (ha : 0 < a) (ha' : a < 1/2)
    (hm : Margin K a) (hu : Meet.Restart.Tight U)
    (hs : ∀ b : A, Summable fun n : ℕ =>
      ∫ ω, |(((Sensor.step Δ K)^[n+2] U).law ω).mass b -
        (((Sensor.step Δ K)^[n+1] U).law ω).mass b| ∂μ.toMeasure)
    (hq : ∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x)
      atTop (𝓝 (T V x))) :
    ∃ W, Realizes μ Δ K q W a ∧ Sensor.Approaches μ (fun n => (Sensor.step Δ K)^[n] U) W := by
  rw [← ht.table] at hq
  obtain ⟨W,hW,hf,hd,hp,hl⟩ := Sensor.fixed hμ hc U hs hq
  exact ⟨W,⟨ha,ha',hm,hl _ (hm.iterate ha'.le hu Δ),hp,hf,hd⟩,hW⟩

theorem Realizes.translated (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ i : Site, W.sensor.read ω i =
      (Sensor.step Δ K W).sensor.read ω i :=
  ae_all_iff.mpr fun i => (Meet.Restart.preserving hμ i).quasiMeasurePreserving.ae hw.fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
