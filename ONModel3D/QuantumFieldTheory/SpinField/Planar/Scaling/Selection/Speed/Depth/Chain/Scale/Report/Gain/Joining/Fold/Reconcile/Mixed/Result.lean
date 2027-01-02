module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Mixed.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Measure.Priced

/-! Uniform comparison of the displaced list with the original private report and complementary point values. Both the ambient cylinder and the embedding are supplied by the application. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed

open Critical Filter Finset Real TreeJet WordJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index extentBox)
open Lag.Puncture (Measured Units)
open Density.Graph.Measure (Priced)
open Transport (Position)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}

def Restored (l : Filter ℕ) (N : ℕ → ℕ) (U : ℤ → Expansion ℕ A X)
    (q : ℕ → ℤ → Letters A) (K : Channel (width m) A) (g : ℕ)
    (mark : Fin 2 → A → ℝ) (ρ : Spacing) (k P : ℕ) (M C H₁ H₀' : ℝ) (B : ℕ) : Prop :=
  ∃ d : ℕ, ∀ᶠ s in l, ∀ j ∈ Icc d (N s), ∀ x : X, ‖x‖ ≤ 1 →
    ∀ r : ℕ, j ≤ 2*r → r ≤ 2*j → ∀ w, Measured K g mark (q s (-(j:ℤ))) U s j k x w H₀' →
    ∀ (v : List Signal.Mark) (a : Site) (v' : List Signal.Mark), ‖a‖ ≤ (width m:ℝ)^(2*j) →
    Position K g r ρ v' (v.map (Shift.move a)) →
    Priced (Survey.panel K (Entry.thin m g r) mark (v.map (Shift.move a))) U s j k 72 C 1 →
    Units U mark s j k x (v.map (Shift.move a)) H₁ →
    ∀ d : Index w ↪ Index v, (∀ i, v.get (d i) = w.get i) → v.length ≤ w.length + P →
    ∀ S ⊆ box (Probe.size B j), box (extentBox m (2*j)) ⊆ S →
    ∀ h : Survey.sites K (Entry.thin m g j) w ⊆ S, ∀ hv : ∀ i : Index v, (v.get i).1 ∈ S,
      testNorm k 1
        ((Survey.panel K (Entry.thin m g r) mark (v.map (Shift.move a))).series
          (Profile.test U s (-(j:ℤ))) x -
         Lag.read U s j x (value h hv d mark U s j x)) ≤ exp (-M*j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Mixed
end
