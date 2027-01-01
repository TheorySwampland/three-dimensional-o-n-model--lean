module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Projection

/-! Layerwise constants pass through both the central and the extensive sums as constants. -/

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

open Chain.Scale.Report.Gain.Carrier (canon energy)
open Chain.Scale.Report.Gain.Carrier.Balance (partialWord)
open Actual.Update (posterior)
open Actual.Update.Dual (reading)
open Actual.Update.Power (Pair update extract)
open Actual.Reverse (Test Row)
open Actual.Jet (point)
open Recovery.Layer.Band.Tree (combine)

variable {A : Type} {m s n k d : ℕ} {κ : ℝ} {H V W : Layers A}

set_option maxHeartbeats 700000


def Offset (V W : Layers A) : Prop := ∃ c : ℕ → ℝ, ∀ r x, V r x = W r x + c r

namespace Offset

theorem scaled (h : Offset V W) (a : ℝ) : Offset (a • V) (a • W) := by
  obtain ⟨c,h⟩ := h
  refine ⟨fun r => a*c r,fun r x => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,h,mul_add]

theorem add (h : Offset V W) (H : Layers A) : Offset (H + V) (H + W) := by
  obtain ⟨c,h⟩ := h
  refine ⟨c,fun r x => ?_⟩
  simp only [Pi.add_apply,h,add_assoc]

theorem total {I : Type} [Fintype I] {V W : I → Layers A}
    (h : ∀ i, Offset (V i) (W i)) : Offset (∑ i, V i) (∑ i, W i) := by
  choose c hc using h
  refine ⟨fun r => ∑ i, c i r,fun r x => ?_⟩
  simp only [Finset.sum_apply,hc,sum_add_distrib]

theorem extensive (h : Offset V W) (n : ℕ) :
    ∃ a : ℝ, ∀ x, energy V n x = energy W n x + a := by
  obtain ⟨c,h⟩ := h
  refine ⟨∑ r : ↥(range (n/16+1)), ∑ _u : ↥(box (3*n/4)), c r.val,fun x => ?_⟩
  simp only [energy,h,sum_add_distrib]

theorem block (h : Offset V W) (m s : ℕ) :
    ∃ a : ℝ, central m s V = central m s W + a • (1 : Test A (combine s m)) := by
  obtain ⟨c,h⟩ := h
  refine ⟨∑ _u : ↥(box m), ∑ r : ↥(range (s+1)), c r.val,?_⟩
  funext x
  simp only [central,partialWord,h,sum_add_distrib,Pi.add_apply,Pi.smul_apply,Pi.one_apply,
    smul_eq_mul,mul_one]

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

theorem canonical (hq : ∀ S x, 0 < entries q S x) (X : Hilbert q) (a : ℝ) :
    Offset (canon hq (X - a • (Hilbert.tests q).one)) (canon hq X) := by
  exact ⟨fun r => -(if r = 0 then a else 0),fun r x => (layer hq X a r x).trans
    (sub_eq_add_neg _ _)⟩

end Offset

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
