module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Subchart.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Mesh.Cancel
import Mathlib.Tactic.Linarith

/-! Fixed-chart identification. A prepared primitive in the
common chart evaluates to the same head and intrinsic edge that
represent the functional on all normalized quarter pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {Ω x : H}
    {P Q R B : VonNeumannAlgebra H} {I E O T V : Set ℂ}
    {c : ℂ} {s r i o : ℝ}

open Cell (InteriorExact ExteriorExact Resolves index algebra tile)
open UniqueCFT.Entropy.PulseWord.Algebra (join_le join_mono)

variable {A : Set ℂ} {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}

open Cell (envelope)
open Subchart (clip single)
open Twist.Mesh (outside mass)

variable {κ p q u t b a δ : ℝ} {k N : ℕ}
    {f : H → Finset (Finset ι) → ℝ}

local notation "A₀" => envelope κ
local notation "T₀" => (O \ closure I)
local notation "D₀" => clip V D
local notation "E₀" => Echo.weight (single M Ω κ b E T₀ D (M I) (M E) (M O))

structure Fixed (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (κ b : ℝ)
    (D : ι → Set ℂ) (V I E O : Set ℂ) : Prop extends Subchart.Display M Ω κ b D, Shape M V I E O where
  whole : Resolves (envelope κ) D V
  core_mark : Resolves (envelope κ) D I
  disk_mark : Resolves (envelope κ) D E
  hull_mark : Resolves (envelope κ) D O
  region : V ⊆ ball 0 1
  interior : Buffer I E (20*b)
  exterior : Buffer E O (20*b)

namespace Fixed

variable (w : Fixed M Ω κ b D V I E O)
include w

theorem margin : Margin E T₀ b :=
  annulus w.interior w.exterior (by linarith only [w.step])

theorem belt_mark : Resolves A₀ D T₀ := w.hull_mark.sdiff w.core_mark

theorem frame (hd : Read.Dyadic.Detects M Ω) (hi : M T₀ ≤ B)
    (hb : ∀ z ∈ T₀, M (ball z (2*(b/8))) ≤ B) : Subchart.Frame M Ω κ b D E T₀ B :=
  ⟨w.toDisplay,w.disk_mark,w.belt_mark,w.margin,hd,hi,hb⟩

variable [TopologicalSpace.SeparableSpace H]

theorem paired {g : Finset (Finset ι) → ℝ}
    (m : Mesh.Table M x Ω V q b D₀ g) (he : E ⊆ ball 0 q) :
    Reading.onRegion M V D₀ x Ω (Cell.grid (tile V D₀) b) g E =
      single M Ω κ b E T₀ D (M I) (M E) (M O) x := by
  have hv := w.upper.trans w.bound
  have i := Subchart.resolves w.whole w.core_mark (w.lower.trans hv)
  have e := Subchart.resolves w.whole w.disk_mark hv
  have o := Subchart.resolves w.whole w.hull_mark w.bound
  have n := w.toShape.nested m.chart i e o
  obtain ⟨l,r⟩ := far w.region hv w.bound w.step m.fine i e o w.interior w.exterior
    (by linarith only [w.step])
  have g₀ := w.toDisplay.measurement w.whole w.disk_mark w.belt_mark
    (sdiff_subset.trans w.bound) w.margin m.tested
  rw [single,Survey.eq g₀]
  exact w.toDisplay.reading w.whole w.lower w.upper w.bound w.core_mark w.disk_mark w.hull_mark
    m.chart m.tested n l r (m.inside.mono m.chart.net m.tested.unit w.bounded.vacuum.unit he)

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
