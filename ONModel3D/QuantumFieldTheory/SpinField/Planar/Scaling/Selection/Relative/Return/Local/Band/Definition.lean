module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Pairing

/-! Retain the physical interior and exterior readings up to an arbitrary
finite radial energy. The exterior witness keeps its original letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (band_mono)

abbrev cut (Q : FieldLaw 2) (Δ T : ℝ) :=
  Stress.Insertion.Radial.Band (magneticExtension (normalizedKernel Q)) Δ T

def Outer (v : Model Q Δ m A) (T : ℝ) : Prop :=
  ∀ w ∈ cut Q Δ T, ∃ e : Low.Exterior v w, e.state - w ∈ (cut Q Δ T)ᗮ

def Inner (v : Model Q Δ m A) (T : ℝ) : Prop :=
  ∀ w ∈ cut Q Δ T, ∃ (n : ℕ) (f : (↥(box n) → A) → ℝ),
    (v.cylinder f).read v.system - w ∈ (cut Q Δ T)ᗮ

variable {T R : ℝ}

theorem Outer.restrict (h : Outer v T) (hr : R ≤ T) : Outer v R := by
  intro w hw
  obtain ⟨e,he⟩ := h w (band_mono hr hw)
  exact ⟨e,Submodule.orthogonal_le (band_mono hr) he⟩

theorem Inner.restrict (h : Inner v T) (hr : R ≤ T) : Inner v R := by
  intro w hw
  obtain ⟨n,f,hf⟩ := h w (band_mono hr hw)
  exact ⟨n,f,Submodule.orthogonal_le (band_mono hr) hf⟩

theorem Outer.low (h : Outer v T) (ht : 3 ≤ T) : Low.Outer v :=
  fun w hw => ⟨(h.restrict ht w hw).choose⟩

theorem Inner.low (h : Inner v T) (ht : 3 ≤ T) : Low.Inner v := h.restrict ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
