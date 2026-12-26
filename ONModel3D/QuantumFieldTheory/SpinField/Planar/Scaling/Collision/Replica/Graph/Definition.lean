module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Definition

/-! The positive vertical tilt is an ordinary ferromagnetic XY graph
on the two layers. Its vertical edge has rate v in each direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica

open NonGaussian.Bridge

variable {I E : Type}

def double (g : Graph I E) (v : I → ℝ) (hv : 0 ≤ v) :
    Graph (Bool × I) ((Bool × E) ⊕ I) where
  left := Sum.elim (fun x => (x.1, g.left x.2)) (fun i => (true, i))
  right := Sum.elim (fun x => (x.1, g.right x.2)) (fun i => (false, i))
  coupling := Sum.elim (fun x => g.coupling x.2) (fun i => 2 * v i)
  nonneg := by
    rintro (x | i)
    · exact g.nonneg x.2
    · exact mul_nonneg zero_le_two (hv i)

theorem double_mono (g : Graph I E) {v w : I → ℝ} (hv : 0 ≤ v) (h : v ≤ w) :
    (double g v hv).coupling ≤ (double g w (hv.trans h)).coupling := by
  rintro (x | i)
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (h i) zero_le_two

theorem double_charge (g : Graph I E) {v w : I → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) :
    (double g v hv).charge = (double g w hw).charge := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica
end
