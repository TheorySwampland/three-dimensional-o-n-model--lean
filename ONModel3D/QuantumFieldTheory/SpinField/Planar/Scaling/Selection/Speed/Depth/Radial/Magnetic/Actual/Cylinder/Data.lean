module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Axis

/-! Moving data viewed at every fixed offset from the middle time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}

structure Data (v : Model Q Δ m A) (D : Detector A X) (x : X) (U : Ultrafilter ℕ) where
  R : ℕ → ℕ
  S : ℕ → ℕ
  N : ℕ
  κ : ℝ
  q : ℕ → ℕ → Letters A
  Y : ∀ s, Jet.Field (q s)
  F : ∀ s, Jet.Law A (S s)
  hκ : 0 < κ
  hq : ∀ s i, Lower (q s i) κ
  hh : ∀ s i, Homogeneous (q s i)
  hN : D.sites ⊆ box N
  hs : ∀ s, N ≤ S s
  time : Tendsto R U atTop
  panel : Tendsto S U atTop
  words : ∀ j, Words U (fun s => q s (index R j s)) v.q
  axis : Jet.Axis U R v.U.letter v.interior hκ hq hh D hN hs x Y F

namespace Data

variable (w : Data v D x U)

def base (j : ℤ) (s : ℕ) := w.q s (index w.R j s)

def vec (n : ℕ) (j : ℤ) (s : ℕ) : Hilbert (w.base j s) :=
  w.Y s n (index w.R j s)

def row (n : ℕ) (j : ℤ) (s : ℕ) : Reverse.Row A (w.S s) :=
  w.F s n (index w.R j s)

theorem prob (j : ℤ) : Base U (w.base j) v.q :=
  ⟨fun s => positive (w.hq s _) w.hκ,model_positive v,w.words j⟩

theorem forward (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ j, ∀ᶠ s in U,
      Source.Bound (w.base j s) k d (C * Axis.growth γ j) (w.vec n j s) := by
  obtain ⟨d,hd,h⟩ := w.axis.forward n k hk
  refine ⟨d,hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h₁⟩ := h γ hγ
  refine ⟨C,hC,fun j => ?_⟩
  filter_upwards [h₁,inside w.time j] with s hs hi
  rw [← hi.growth]
  exact hs _ hi.room.le

theorem backward (n : ℕ) :
    ∃ k a : ℕ, 2 ≤ k ∧ ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ j, ∀ᶠ s in U,
      Reverse.Cost (w.base j s) k a (C * Axis.growth γ j) (w.row n j s) := by
  obtain ⟨k,a,hk,h⟩ := w.axis.backward n
  refine ⟨k,a,hk,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h₁⟩ := h γ hγ
  refine ⟨C,hC,fun j => ?_⟩
  filter_upwards [h₁,inside w.time j] with s hs hi
  rw [← hi.growth]
  exact hs _ hi.room.le

end Data

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
