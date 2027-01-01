module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Weight

/-! A signed row applied to the canonical projection costs a bounded multiple of its spatial budget independently of the box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology


namespace Center

open Chain.Scale.Report.Gain.Carrier (canon canon_sum layer_size)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord partial_expand)
open Chain.Scale.Report.Gain.Carrier.Feedback (expand_one)
open Actual.Reverse (Test Row lift Cost normAt)
open Actual.Jet (Graded canonical)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {s n k a : ℕ} {d D B : ℝ} {q : Letters A}
    (hp : ∀ S x, 0 < entries q S x)

set_option maxHeartbeats 700000


theorem partial_bound {F : Row A s} {H : Layers A} (hf : Cost q k a B F)
    (hB : 0 ≤ B) (hd : 0 < d) (h : Decays q k d D H) :
    |F (partialWord H s)| ≤ B * (price a d * D) := by
  let t := range (s+1)
  let v (j : ↥t) := lift (Nat.lt_succ_iff.mp (mem_range.mp j.property)) (H j.val)
  have he : partialWord H s = ∑ j : ↥t, v j := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j : ↥t, B * ((1+(j.val:ℝ))^a * layer_size q k H j.val) := by
      refine sum_le_sum fun j _ => ?_
      rw [← mul_assoc]
      exact hf.bound _ (Nat.lt_succ_iff.mp (mem_range.mp j.property)) (H j.val)
    _ = B * ∑ j ∈ t, (1+(j:ℝ))^a * layer_size q k H j := by
      rw [← mul_sum]
      exact congrArg (B * ·) (sum_attach t fun j => (1+(j:ℝ))^a * layer_size q k H j)
    _ ≤ _ := mul_le_mul_of_nonneg_left (weighted a hd h t) hB

theorem observe_bound {F : Row A s} {X : Hilbert q} (hf : Cost q k a B F)
    (hB : 0 ≤ B) (hk : 1 ≤ k) (hd : 0 < d) (h : Source.Bound q k d D X) :
    |F (observe hp s X)| ≤ B * (price a (d/2) * (Source.factor d*D)) := by
  rw [observe_eq]
  exact partial_bound hf hB (half_pos hd)
    ((h.canonical hp hk hd).mono (by omega) le_rfl le_rfl)

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
