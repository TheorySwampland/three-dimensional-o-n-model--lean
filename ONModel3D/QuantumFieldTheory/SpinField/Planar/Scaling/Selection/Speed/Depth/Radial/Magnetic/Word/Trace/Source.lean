module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Real

/-! Use the same wide source expansion for every narrower path and for both choices of the comparison law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace

open Critical Reference Finset Filter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Latent (Consistent)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Track (Long)
open Magnetic.Word.Random (Kernel)
open Meet (PositiveScale window depth)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {K : Channel (width m) A} {U : ℤ → Reference.Expansion ℕ A X}
    {p z : ℕ → ℤ → Letters A} {l L : Filter ℕ} {T N j : ℕ → ℕ}

structure Source (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A)
    (z : ℕ → ℤ → Letters A) (U : ℤ → Reference.Expansion ℕ A X) : Prop where
  positive : ∀ s i S y, 0 < entries (z s i) S y
  reads : ∀ s i S, Reads (entries (z s i) S) U s i
  consistent : Consistent U
  whole : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Long L j T →
    Actual.Integrability.Whole L (Probe.scale j) T z U
  moments : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Long L j T →
    Actual.Offset.Moments L (Probe.scale j) T z U
  forward : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Long L j T →
    Survey.Forward L (Probe.scale j) T K U
  updates : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Long L j T → Toll.Updates L j K z
  controlled : ∀ L ≤ l, ∀ j : ℕ → ℕ, Tendsto j L atTop → Long L j T →
    Track.Controlled K L j z U
  screened : ∀ j : ℕ → ℕ, Tendsto j l atTop → Long l j T → Track.Screened K l j z

structure Target (l : Filter ℕ) (T : ℕ → ℕ) (K : Channel (width m) A)
    (p : ℕ → ℤ → Letters A) : Prop where
  positive : ∀ s i S y, 0 < entries (p s i) S y
  updates : ∀ j : ℕ → ℕ, Tendsto j l atTop → Long l j T → Toll.Updates l j K p
  screened : ∀ j : ℕ → ℕ, Tendsto j l atTop → Long l j T → Track.Screened K l j p

theorem Source.cost [Nonempty A] (h : Source l T K z U)
    (hl : L ≤ l) (hj : Tendsto j L atTop) (ht : Long L j T) : Cost L j K U :=
  Toll.cost hj ht (h.whole L hl j hj ht) (h.moments L hl j hj ht)
    h.positive h.reads h.consistent (h.updates L hl j hj ht)
    (h.forward L hl j hj ht) (h.controlled L hl j hj ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Trace
end
