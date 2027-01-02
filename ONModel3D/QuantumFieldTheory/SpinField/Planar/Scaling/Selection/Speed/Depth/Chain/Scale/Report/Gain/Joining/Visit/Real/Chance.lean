module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Real.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! Evaluate the matrix on the actual active children and retain their complete joint distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open MeasureTheory Reference Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {A Θ : Type} [Fintype A] [Fintype Θ]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {l Δ B : ℝ} {K : Channel (width m) A}
    {f : Report.Fourier m A Θ Δ B} {mark : Fin 2 → A → ℝ}

theorem push_chance (h : f.Realizes K mark l) (q : Letters A) (t : Letter.Pattern A) :
    entries (K.push q) t.1 t.2 =
      ∑ a : ↥(children m l t.1) → A, factors K t (covers_next m l t.1) a *
        entries q (children m l t.1) a := by
  let D : Detector A ℝ := ⟨children m l t.1,factors K t (covers_next m l t.1)⟩
  have ht : entries (K.push q) t.1 t.2 = D.read q := by
    rw [K.entries_push,D.read_eq_integral]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => factor_eq h t
      (covers_next m l t.1) z)
  rw [ht,Detector.read,Detector.eval]
  exact sum_congr rfl fun a _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
