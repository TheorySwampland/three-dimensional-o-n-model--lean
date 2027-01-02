module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Layer.Outer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Belt.Region

/-! The three nested regions, prior to choosing a mesh.
Terminal pieces need no nonempty auxiliary inner disk. -/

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

structure Shape (M : Set ℂ → VonNeumannAlgebra H) (V I E O : Set ℂ) : Prop where
  lower : I ⊆ E
  upper : E ⊆ O
  bound : O ⊆ V
  core : InteriorExact M V I
  disk : Exact.Both M V E
  hull : ExteriorExact M V O
  inner : InteriorExact M E I
  outer : ExteriorExact M V (O \ closure E)
  belt : ExteriorExact M V (O \ closure I)

theorem Shape.nested (w : Shape M V I E O) (g : Cell.Chart M V D)
    (i : Resolves V D I) (e : Resolves V D E) (o : Resolves V D O) :
    Belt.Nested (algebra M V D) (index V D I) (index V D E) (index V D O) :=
  Pair.nested_of g i e o w.lower w.upper w.core w.disk.first w.disk.second w.hull
    w.inner w.outer w.belt

theorem terminal (m : Seamless M) (he : IsOpen E) (ho : E ⊆ O) (hv : O ⊆ V)
    (hd : Exact.Both M V E) (hh : ExteriorExact M V O) (ht : InteriorExact M O E) :
    Shape M V ∅ E O :=
  ⟨empty_subset _,ho,hv,inner_empty m _,hd,hh,inner_empty m _,
    outer_of_inner m hh ht he ho hv,by simpa only [closure_empty,sdiff_empty] using hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Layer
end
