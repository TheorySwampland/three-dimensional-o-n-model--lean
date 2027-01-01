module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Map

/-! Combinations, products with bounded Borel coefficients, and changes of input preserve normality of the test action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

variable {D E : Map P Q}

theorem row_bound (D : Map P Q) (x : P) : ‖atRow x D‖ ≤ ‖D‖ :=
  ((Table.eval x).opNorm_comp_le D).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Table.eval_contract _))

def Normal.measure (h : Normal D) (x : P) : N Q := ⟨_,h x⟩

theorem Normal.measure_eval (h : Normal D) (x : P) (f : Table.Map Q) :
    N.eval _ (h.measure x) f = D f x := rfl

theorem Normal.act (h : Normal D) (μ : N P) : (N.eval _ μ).comp D ∈ normal Q := by
  intro f C hC hf ht
  refine μ.property (fun n => D (f n)) (‖D‖*C) (mul_nonneg (norm_nonneg _) hC)
    (fun n => D.le_of_opNorm_le_of_le le_rfl (hf n)) ?_
  exact fun x => h x f C hC hf ht

theorem Normal.comp {L : Map Q R} (h : Normal D) (hl : Normal L) :
    Normal (D.comp L) := fun x => hl.act (h.measure x)

theorem Normal.add (h : Normal D) (g : Normal E) : Normal (D+E) := by
  intro x
  rw [map_add]
  exact (normal Q).add_mem (h x) (g x)

theorem Normal.sum {ι : Type} (s : Finset ι) {f : ι → Map P Q}
    (h : ∀ i ∈ s, Normal (f i)) : Normal (∑ i ∈ s, f i) := by
  intro x
  rw [map_sum]
  exact (normal Q).sum_mem fun i hi => h i hi x

theorem normal_times (c : Table.Map P) : Normal (times c) := by
  intro x f C _ _ ht
  simpa only [mul_zero] using! (ht x).const_mul (c x)

theorem normal_pre {f : P → Q} (hf : Measurable f) : Normal (N.pre f hf) := by
  intro x u C _ _ ht
  simp only [atRow_apply,N.pre_apply]
  exact ht (f x)

theorem normal_pull {f : P → Q} {w : P → ℝ} {K : ℝ} (hf : Measurable f)
    (hw : Measurable w) (hK : 0 ≤ K) (h : ∀ x, |w x| ≤ K) :
    Normal (N.pull f w hf hw hK h) :=
  fun x => N.normal_image f w hf hw hK h (N.dirac x)

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
