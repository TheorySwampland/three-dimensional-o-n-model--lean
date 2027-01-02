module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Post
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Advance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Record

/-! Data at a single visit of the true law. It is shared by all directions in the unit ball and all polynomial-length paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
variable [MeasurableSpace A] {q q' : Letters A}
    {Y : Type} [Fintype Y] {D : Kernel (↥S → A) Y}
    {L : Kernel ((↥S → A) × Y) I} {R : Kernel ((↥S → A) × Y) J}

local notation "Q" => triple D L R
local notation "E" => add D L
local notation "P" => add D R

variable [MeasurableSingletonClass A]

structure Status (K : Channel (width m) A) (z : ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (s j k d N B : ℕ) (M : ℝ) : Prop where
  positive : ∀ i S y, 0 < entries (z i) S y
  reads : ∀ i S, Reads (entries (z i) S) U s i
  price : ∀ n ≤ j^B, ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I]
    (F : Kernel (↥S → A) I), Trace.Path K B j n i F → ∀ x : X, ‖x‖ ≤ 1 → Charge F U s i x k d M
  forward : ∀ i : ℤ, i.natAbs ≤ B*j → ∀ x : X, ‖x‖ ≤ 1 →
    Survey.Advances K (U i) (U (i+1)) s x k (Probe.size B j) (Collar.base j^N)
  source : ∀ i : ℤ, i.natAbs ≤ B*j → Track.RealStep K (z i) N B j
  determinant : ∀ r ≤ k, ∀ i : ℤ, i.natAbs ≤ B*j → Track.Local K (z i) U r 1 N B s j i

def Aligned (U : ℤ → Reference.Expansion ℕ A X) (s s' j k B : ℕ) (x x' : X) (δ : ℝ) :=
  ∀ i : ℤ, ∀ {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
      Support B j i S → Near B j F → distance U s s' i x x' k F ≤ δ

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem small (hb : Budget α M δ H ε η k d) : 0 ≤ ε := hb.margin.trans hb.unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
