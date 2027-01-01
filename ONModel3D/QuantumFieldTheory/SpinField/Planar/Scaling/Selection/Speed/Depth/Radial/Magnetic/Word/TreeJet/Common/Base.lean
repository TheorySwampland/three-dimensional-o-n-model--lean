module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Common.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Production.Table

/-! The indicated real probability is the constant coefficient on every initial cylinder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset WordJet PowerSeries Reference Meet
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent Meet.Green
open Selection.Layer.Word (Approach Transform)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
    {t : Base ℕ V (E →L[ℝ] ℝ)}
    {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
    {U : ℤ → Reference.Expansion ℕ A X} {s : ℕ} {n : ℤ}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {N : ℕ → ℕ}
    {D : Detector A X} {L : Transform V (E →L[ℝ] ℝ)} {H : FormalMultilinearSeries ℝ V V}
    {q : Letters A} {Q : Reading.Sample B q} {u₀ : E →L[ℝ] ℝ}
    {z : ℕ → ℤ → Letters A} {Z₀ : ∀ s i, Reading.Sample B (z s i)}

theorem baseline (h : Approach l N t Z₀ H L Q u₀)
    (hs : Compare.Response l N t B.mass (B.cylinders.operator D) r)
    (s : ℕ) (n : ℤ) : Baseline (B.cylinders.words t r) s n := by
  constructor
  · intro S w
    rw [Survey.at_word h hs]
    exact (Z₀ s n).positive S w
  intro S
  simp only [Survey.at_word h hs,Reading.total]

theorem probability (h : Approach l N t Z₀ H L Q u₀)
    (hs : Compare.Response l N t B.mass (B.cylinders.operator D) r)
    (s : ℕ) (n : ℤ) (S : Finset Site) (x : X) (y : ↥S → A) :
    (table (baseline h hs s n) S x).base y = entries (z s n) S y := by
  rw [Model.base,table,origin]
  exact Survey.at_word h hs _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
