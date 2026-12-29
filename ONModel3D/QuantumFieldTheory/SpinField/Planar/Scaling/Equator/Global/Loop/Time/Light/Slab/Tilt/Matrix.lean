module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Tilt.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Scale

/-! # Positive finite angled transfer and its uniform heat trace -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt

open StatisticalMechanics Cylinder Filter
open scoped ComplexOrder Topology Matrix.Norms.L2Operator Matrix


open Matrix

abbrev Layer (n : ℕ) (l b : ℕ+) := Skew.Row (Angular.Bits n) l.val b.val

variable (n : ℕ) (l b : ℕ+)

def half : Matrix (Layer n l b) (Layer n l b) ℝ := Skew.Q (w n) (edge n) l.val b.val

def transfer : Matrix (Layer n l b) (Layer n l b) ℂ :=
  (half n l b * (half n l b)ᵀ).map Complex.ofRealHom

theorem transfer_pos : (transfer n l b).PosSemidef := by
  have h : (half n l b)ᵀ.map Complex.ofRealHom =
      ((half n l b).map Complex.ofRealHom)ᴴ := by
    ext i j
    simp [conjTranspose_apply]
  rw [transfer, Matrix.map_mul, h]
  exact posSemidef_self_mul_conjTranspose _

theorem transfer_trace (k : ℕ+) : (transfer n l b ^ k.val).trace = Z n k l b := by
  rw [transfer,← Matrix.map_pow,← AddMonoidHom.map_trace,Z,Skew.diagonal]
  rfl

/-- Two tilted steps have twice the volume of a single ordinary layer
with the same two cross-sectional lengths. -/
def normalized (δ : ℝ) :=
  Slab.scale (transfer n l b) (2 * Flat.area l b + δ)

theorem normalized_pos (δ : ℝ) : (normalized n l b δ).PosSemidef :=
  scale_pos (transfer_pos n l b) _

theorem normalized_bound {k : ℕ+} {δ : ℝ}
    (h : Z n k l b ≤ Real.exp (k.val * (2 * Flat.area l b + δ))) :
    ‖normalized n l b δ‖ ≤ 1 ∧ ((normalized n l b δ ^ k.val).trace).re ≤ 1 := by
  have ht : (transfer n l b ^ k.val).trace.re ≤ Real.exp (k.val * (2 * Flat.area l b + δ)) := by
    rwa [transfer_trace, Complex.ofReal_re]
  exact ⟨scale_norm_le (transfer_pos n l b) k.pos ht, scale_trace_le ht⟩

theorem critical_matrix {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ R in Shape.widths, ∀ᶠ n in atTop, ∀ k l b : ℕ+,
      R ≤ k → R ≤ l → R ≤ b → l.val ≤ C*R.val → b.val ≤ C*R.val → Even b.val →
      ‖normalized n l b δ‖ ≤ 1 ∧ ((normalized n l b δ ^ k.val).trace).re ≤ 1 := by
  filter_upwards [critical_upper hδ hC] with R hR
  filter_upwards [hR] with j hj k l b hk hl hb hl' hb' he
  exact normalized_bound j l b (hj k l b hk hl hb hl' hb' he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Tilt
end
