module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Envelope.Product

/-! # Local integrability for a pair of pinned magnetic legs -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid

open QFTInfra.Foundation MeasureTheory

open Insertion

/-- A common compact observation region suffices for any finite order.
The two offsets may coincide and the center may be among the spectators. -/
theorem twoVertex_integrable {p : ℝ} (hp : 0 < p) (hp' : p < 3) (v : Point 2) (n : ℕ) :
    LocallyIntegrable (fun z : Config 2 (n+1) => ∏ i, twoVertex p v (z 0) (Fin.tail z) i) := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  let L := Metric.closedBall (0 : Point 2) R
  have hL : volume L ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have : IsFiniteMeasure ((volume : Measure (Point 2)).restrict L) :=
    isFiniteMeasure_restrict.mpr hL
  have hc := rowControl (Δ := p/2) (half_pos hp) (by linarith) hL one_pos
  have hi := TwoPointRow.product_integrable hp hc v n
  have he : (volume : Measure (Config 2 (n+1))).restrict (Set.univ.pi fun _ => L) =
      Measure.pi (fun _ => volume.restrict L) :=
    Measure.restrict_pi_pi (fun _ : Fin (n+1) => (volume : Measure (Point 2))) (fun _ => L)
  rw [← he] at hi
  refine IntegrableOn.mono_set hi fun z hz i _ => ?_
  rw [show L = Metric.closedBall (0 : Point 2) R from rfl, Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm z i).trans (hR z hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.ContactGrid
end
