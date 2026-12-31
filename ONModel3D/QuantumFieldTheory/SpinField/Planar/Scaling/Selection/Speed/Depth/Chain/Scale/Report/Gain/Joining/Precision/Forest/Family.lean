module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Tree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plot
import Mathlib.Tactic.Positivity

/-! Compare a tree to its actual family, at its own scale.
The comparison of radii uses the owner of each item and does
not require making any choice of inverse numbering. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram Network.Diagram.Forest
open Finset (univ)
open Real (exp)
open scoped Classical

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {P : Layout Volume.Space Ω}
    {A B L C K ρ ε D η : ℝ} {w : Flow.Family}

abbrev picture (w : Flow.Family) := Flow.draw (Flow.kinds w) w.2

def Registered (A B L D : ℝ) (w : Flow.Family) : Prop :=
  ∀ i ∈ roots A B (picture w) univ, cap B L (picture w) i ≤ D

theorem charge_le (h : Valid A B (picture w)) (hA : 1 < A) (hB : A^2 < B)
    (hL : 1 ≤ L) (hL' : 2*L ≤ A) (hD : Registered A B L D w) :
    ∑ i ∈ roots A B (picture w) univ, charge A B L (picture w) i ≤ Flow.gaps w.2 D := by
  have hb : 0 < B := (sq_nonneg A).trans_lt hB
  unfold charge Flow.gaps
  refine omega_many (fun i => (w.2 i).first_pos) (fun _ _ _ => positive hb (picture w) _) ?_
    ((siblings h hA hB hL' none).mono_on (fun j _ => balls_room hA hB hL (picture w) j)) hD
  intro i _ k
  refine ⟨Flow.owner (Flow.kinds w) (first k.val), Flow.center_draw _, ?_⟩
  unfold scales picture
  rw [Flow.size_draw]
  exact le_mul_of_one_le_right (Flow.Item.first_pos _).le
    (one_le_pow₀ ((one_le_pow₀ hA.le).trans hB.le))

def scaleWeight (C ρ η ε D : ℝ) (w : Flow.Family) :=
  C ^ w.1 * ρ ^ (Flow.count w.2) *
    exp (η*(1+w.1+Flow.count w.2) + ε*Flow.gaps w.2 D)

theorem Tree.registered {X : Branch (Flow.form (Flow.kinds w)) → Ω → ℝ}
    (t : Tree P μ A B L C K ρ ε (picture w) X) (h : Control A B L C K ρ ε)
    (hη : 0 ≤ η) (hD : Registered A B L D w) :
    Bound P μ (region A B L (picture w) none) (reading A B (picture w) X none)
      (scaleWeight C ρ η ε D w) := by
  refine (t.bound h (charge_le t.valid h.outer h.ratio h.radius h.margin hD)).mono ?_
  rw [Flow.endpoints_form, Flow.marks_form, scaleWeight]
  have hC := zero_le_one.trans h.one
  have hρ := h.decay.le
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (le_add_of_nonneg_left (by positivity))) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
