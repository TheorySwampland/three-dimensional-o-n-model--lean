module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Product

/-! Use the same scalar height quantizer in every cell. Negating an
index exchanges the two end labels, including their unbounded tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid

open MeasureTheory UniqueCFT.Geometry.Sector.Level.Mesh

private theorem interval_support : Measure.IsOpenPosMeasure (volume : Measure unitInterval) := by
  let i : Piece.Index 1 := fun _ => 0
  have h := Piece.height_positive 1
  have hp := measurePreserving_eval (fun _ : Piece.Index 1 => (volume : Measure unitInterval)) i
  rw [← volume_pi] at hp
  constructor
  rintro s hs ⟨x,hx⟩
  rw [← hp.measure_preimage hs.measurableSet.nullMeasurableSet]
  exact ((hs.preimage (continuous_apply i)).measure_pos volume ⟨fun _ => x,hx⟩).ne'

theorem plan (q : ℕ) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) :
    ∃ (S : Finset unitInterval) (P : Quantize.Plan ↥S (volume : Measure unitInterval)),
      (P.power (Piece.Index q)).Accurate R d := by
  have := interval_support
  obtain ⟨S,P,hP⟩ := Quantize.Plan.exists_accurate (volume : Measure unitInterval) hR hd
  exact ⟨S,P,hP.power (Piece.Index q)⟩

def reverse (m : ℕ) (i : Index m) : Index m :=
  ⟨-i.val,Finset.mem_Icc.mpr ⟨neg_le_neg (bounds i).2,neg_le.mp (bounds i).1⟩⟩

theorem involutive (m : ℕ) : Function.Involutive (reverse m) := by
  intro i
  exact Subtype.ext (neg_neg i.val)

variable {I : Type} {m : ℕ}

def bias (m : ℕ) {E : Type} (F : E → I → ℝ) (e : E) (i : I) :=
  F e i + (2*(m:ℝ))⁻¹

theorem measurable_bias (m : ℕ) {E : Type} [MeasurableSpace E]
    {F : E → I → ℝ} (hF : Measurable F) : Measurable (bias m F) :=
  Measurable.of_eval fun i => ((measurable_pi_apply i).comp hF).add_const _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry.Grid
end
