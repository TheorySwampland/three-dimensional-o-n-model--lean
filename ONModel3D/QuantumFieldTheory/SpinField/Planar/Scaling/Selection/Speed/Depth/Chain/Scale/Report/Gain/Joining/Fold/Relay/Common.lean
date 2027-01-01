module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Weak.Passage

/-! Pair the actual marker and the centered inner input on any one larger cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet Reference
open Meet.Reading (project)
open scoped Classical

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s j : ℕ} {n : ℤ} {S T : Finset Site}

theorem insert_common (h : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (m : Fin 2 → A → ℝ) (w : List Signal.Mark) (ht : Lag.sites j w ⊆ T)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X) :
    let Q := table h T x
    Lag.insertMarked m U s j w V x y =
      Q.law ((marked m U s j w x ∘ project ht) *
        center Q (V x y ∘ project ((Lag.central j w).trans ht))) := by
  intro Q
  rw [insert_read h]
  change _ = Q.law (_ * center (table h T x) ((V x y ∘ Lag.core j w) ∘ project ht))
  rw [center_project h hc ht]
  exact (table_project h hc ht x
    (marked m U s j w x * center (table h (Lag.sites j w) x) (V x y ∘ Lag.core j w))).symm

theorem center_core (h : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (ht : box (j^2) ⊆ T) (x : X) (V : (↥(box (j^2)) → A) → Direction) :
    center (table h T x) (V ∘ project ht) =
      report (Kernel.reveal (project ht)) (center (table h (box (j^2)) x) V) := by
  rw [Kernel.report_reveal,center_project h hc ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
