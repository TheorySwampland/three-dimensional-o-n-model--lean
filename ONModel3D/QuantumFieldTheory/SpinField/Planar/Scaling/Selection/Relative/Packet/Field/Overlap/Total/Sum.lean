module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean.Bound

/-! Report aggregation for an arbitrary finite family. Both field
responses are combined before pairing with the observed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open UniqueCFT.Report (Law)
open Finset
open scoped Classical RealInnerProductSpace

variable {A I : Type} [Fintype A] [Fintype I] {μ : FieldLaw 2} {W : Reader A}

theorem variation_sum (V : I → Field 2 → A → ℝ) (ω : Field 2) :
    Variation (∑ i, V i) ω ≤ ∑ i, Variation (V i) ω := by
  simp only [Variation,Finset.sum_apply]
  rw [Finset.sum_comm (s := (univ : Finset I))]
  exact sum_le_sum fun b _ => abs_sum_le_sum_abs _ _

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {F : I → Hilbert q} {H : I → Field 2 → ℝ} {V : I → Field 2 → A → ℝ}

theorem Report.sum (hr : ∀ i, Report μ W (F i) (H i) (V i))
    (hH : ∀ i, Measurable (H i)) (hV : ∀ i b, Measurable (fun ω => V i ω b))
    (hb : ∀ i, ∃ B, ∀ ω, |H i ω| ≤ B ∧ Variation (V i) ω ≤ B) :
    Report μ W (∑ i, F i) (∑ i, H i) (∑ i, V i) := by
  intro S hs x
  rw [inner_sum]
  simp_rw [fun i => hr i S hs x]
  have hi (i : I) : Integrable (fun ω =>
      H i ω * probability W S x ω + inserted W (V i) S hs x ω) μ.toMeasure := by
    exact (Push.score_integrable μ W (hH i) (hV i) (hb i) S x).congr
      (.of_forall (Push.score_origin W (H i) (V i) S hs x))
  rw [← integral_finsetSum _ fun i _ => hi i]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [inserted,sum_add_distrib,Finset.sum_apply,sum_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
