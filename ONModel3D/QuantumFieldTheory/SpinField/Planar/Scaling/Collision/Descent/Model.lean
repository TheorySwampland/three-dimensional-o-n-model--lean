module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Factor

/-! The two short edges are normalized separately. At zero long-edge
degree the two neutral groups are independent. No restriction on the
roots of the central edge is imposed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Polynomial Stable

structure Model (d : ℕ) (F : Data Bool) : Prop extends Strip d F where
  mirror : ∀ p n, F p n = F n p
  unit : entry F 1 0 0 1 = 1
  second : entry F 2 0 0 2 = 2 * (1 - (d:ℝ)⁻¹)
  neutral : ∀ m n, m ≤ d → n ≤ d →
    entry F m n n m = entry F m 0 0 m * entry F n 0 0 n

def rate (d k : ℕ) : ℝ := (k:ℝ) * ((d:ℝ) + 1 - k) / d

variable {d : ℕ} {F : Data Bool}

theorem Model.factor (h : Model d F) {j m n : ℕ} (hj : j ≤ d) (hm : m ≤ d-j) (hn : n ≤ d-j) :
    weight F j m n =
      weight F j 0 0 * (base d ^ (d-j)).coeff m * (base d ^ (d-j)).coeff n :=
  Strip.factor h.mirror (fun _ ht => h.pencil h.unit h.second h.neutral ht) hj hm hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
end
