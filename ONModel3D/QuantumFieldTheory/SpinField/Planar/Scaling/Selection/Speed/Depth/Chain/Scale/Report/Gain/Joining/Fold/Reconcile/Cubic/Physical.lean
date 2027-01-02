module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Physical.Signal

/-! Specialize the signed formulas to the measured alphabet and its physical
mark. Both evaluations read the original series at the same retained depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Filter Finset Reference PowerSeries Network
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Model)
open Magnetic.Word.Geometry (Ready)
open Contact (marks)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {Q : FieldLaw 2} {Δ ε : ℝ} {m G s j : ℕ}
    {V : Model Q Δ m (A × Tag.Bits)} {φ : Group3 →* Equiv.Perm A}
    {U : ℤ → Expansion ℕ (A × Tag.Bits) X} {g : Filter ℕ} {T : ℕ → ℕ}
    {κ : Type} {F : Flow.Frame κ} {w w' : List Signal.Mark}

theorem colored (hv : V.U.letter = bits φ) : Colored V.U.letter (Seed.mark V) := by
  rw [hv]
  exact tagged φ _

local notation "P" => Profile.sample (Survey.sample V G 4) U

theorem perm (hv : V.U.letter = bits φ) (h : w.Perm w') : P s j w = P s j w' :=
  permuted V.interior (Actual.Physical.respects V) (colored hv) h

theorem physical (hv : V.U.letter = bits φ) (hr : Retained g T V.U.letter U)
    (b : Flow.Mark.Book κ) (hm : F.period = (width m:ℝ)) (hb : b.unit.val ≤ 1)
    (he : 0 ≤ ε) (hg : 0 < G) (hε : 16 ≤ (G:ℝ)*ε) :
    ∃ D ≥ (1:ℝ), ∀ k : ℕ, ∀ᶠ s in g, ∀ j ≤ T s,
      ∀ t : F.Tone, Meet.Weight.start D (F.size t) ≤ j → ∀ w, Ready ε t j w →
      ∀ a : Group3, ∀ x, ∀ d ≤ k, coeff d (P s j ((marks b t j w).map (turnMark a)) x) =
        sign a (marks b t j w) * coeff d (P s j (marks b t j w) x) :=
  hr.ready V.interior (Actual.Physical.respects V) (colored hv) b hm hb he hg hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
