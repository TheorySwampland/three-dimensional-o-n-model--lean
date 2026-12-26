module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Group.Series.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Read

/-! Three copies of one finite graph. The two leaves have separate
vertical couplings to the center and no edges between them. External
counts on either leaf are conjugated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star

open NonGaussian.Bridge

abbrev Node := Option Bool

variable {I E : Type}

def layers {α : Type} (x y z : I → α) : Node × I → α
  | (none, i) => x i
  | (some true, i) => y i
  | (some false, i) => z i

def star (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    Graph (Node × I) ((Node × E) ⊕ Bool × I) where
  left := Sum.elim (fun x => (x.1, g.left x.2)) (fun x => (none, x.2))
  right := Sum.elim (fun x => (x.1, g.right x.2)) (fun x => (some x.1, x.2))
  coupling := Sum.elim (fun x => g.coupling x.2) (fun x => 2 * (if x.1 then v x.2 else w x.2))
  nonneg := by
    rintro (x | ⟨_ | _, i⟩)
    · exact g.nonneg x.2
    · exact mul_nonneg zero_le_two (hw i)
    · exact mul_nonneg zero_le_two (hv i)

theorem star_mono (g : Graph I E) {v w v' w' : I → ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : v ≤ v') (k : w ≤ w') :
    (star g v w hv hw).coupling ≤ (star g v' w' (hv.trans h) (hw.trans k)).coupling := by
  rintro (x | ⟨_ | _, i⟩)
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left (k i) zero_le_two
  · exact mul_le_mul_of_nonneg_left (h i) zero_le_two

variable [Fintype I] [Fintype E]

def reading (g : Graph I E) (v w : I → ℝ) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (p n s t h l : I → ℕ) : ℝ :=
  vacuum (star g v w hv hw) 1 / vacuum g 1 ^ 3 *
    Sector.residual (star g v w hv hw) 1 (layers p t l) (layers n s h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Star
end
