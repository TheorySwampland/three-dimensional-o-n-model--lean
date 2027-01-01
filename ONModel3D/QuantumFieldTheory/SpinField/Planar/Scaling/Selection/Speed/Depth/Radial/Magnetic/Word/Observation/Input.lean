module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Track.Real

/-! All observations use the same step size, displacement and two laws, independently of the actual sequence of postprocessings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
variable {η H δ : ℝ} {N : ℕ} {v z : ℤ → Letters A}

variable [MeasurableSingletonClass A]

structure Input (K : Channel (width m) A) (v z : ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (s j k d N B : ℕ)
    (x : X) (α M δ : ℝ) : Prop where
  price : ∀ n ≤ j^B, ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I]
    (F : Kernel (↥S → A) I), Trace.Path K B j n i F → Charge F U s i x k d M
  initial : ∀ (i : ℤ), i.natAbs ≤ B*j →
    ∀ {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
      Near B j F → tested U s i (v i) (α • x) k F ≤ δ
  update : ∀ i : ℤ, i.natAbs ≤ B*j → K.push (v i) = v (i+1)
  forward : ∀ i : ℤ, i.natAbs ≤ B*j →
    Survey.Advances K (U i) (U (i+1)) s (α • x) k (Probe.size B j) (Collar.base j^N)
  target : ∀ i : ℤ, i.natAbs ≤ B*j → Track.RealStep K (v i) N B j
  source : ∀ i : ℤ, i.natAbs ≤ B*j → Track.RealStep K (z i) N B j
  determinant : ∀ r ≤ k, ∀ i : ℤ, i.natAbs ≤ B*j → Track.Local K (z i) U r 1 N B s j i

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem relax {Ω Y : Type} {w : Ω → ℝ} {S : Finset Ω} {b : Ω → Y} {f : Ω → Ω → Ω}
    (h : Shield.mix S w b f η) (hh : η ≤ δ) : Shield.mix S w b f δ :=
  fun t ht g hg => (h t ht g hg).trans (mul_le_mul_of_nonneg_left hh ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
