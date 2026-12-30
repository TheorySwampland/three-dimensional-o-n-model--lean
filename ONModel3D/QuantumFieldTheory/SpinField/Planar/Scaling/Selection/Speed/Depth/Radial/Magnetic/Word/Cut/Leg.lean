module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Geometry.Word

/-! Each endpoint keeps its physical unit. At a template the unit
is the wall scale times the fixed short leg. The coefficient uses the
base exponent and has definitionally unchanged support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut

open Critical Network Diagram Eliminate
open QFTInfra.Foundation (Point)
open scoped Classical

variable {s : Shape} {κ : Type} {a b : ℝ} (τ : Spacing)

def label (B : ℝ) (hB : 0 < B) (x : Data s) : Atom s → Point 2 × Spacing × Fin 2
  | .inl i => x.1 i
  | .inr (i,j,p,k) =>
      ((x.2 i).1 + Geometry.scale B x i j • p,
       ⟨Geometry.scale B x i j * τ.val,mul_pos (Geometry.scale_pos hB x i j) τ.property⟩,k)

theorem label_leg (B : ℝ) (hB : 0 < B) (x : Data s) (i : Leg s) :
    label τ B hB x (.inl i) = x.1 i := rfl

theorem label_wall (B : ℝ) (hB : 0 < B) (x : Data s) (i : Chain s) (j : ℕ)
    (p : Point 2) (k : Fin 2) :
    label τ B hB x (.inr (i,j,p,k)) =
      ((x.2 i).1 + Geometry.scale B x i j • p,
       ⟨Geometry.scale B x i j * τ.val,mul_pos (Geometry.scale_pos hB x i j) τ.property⟩,k) := rfl

theorem label_loc (B : ℝ) (hB : 0 < B) (x : Data s) (u : Atom s) :
    (label τ B hB x u).1 = Geometry.loc B x u := by cases u <;> rfl

theorem label_color (B : ℝ) (hB : 0 < B) (x : Data s) (u : Atom s) :
    (label τ B hB x u).2.2 = Geometry.color x u := by cases u <;> rfl

def unitCoeff (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (k : κ) : Label a b →₀ ℝ where
  support := (c k).support
  toFun w := c k w * ((τ.val ^ Δ)^w.val.length)⁻¹
  mem_support_toFun w := by
    have h := pow_ne_zero w.val.length (Real.rpow_pos_of_pos τ.property Δ).ne'
    rw [(c k).mem_support_toFun w]
    exact ⟨fun hx => mul_ne_zero hx (inv_ne_zero h),fun hx he => hx (by change c k w = 0 at he; rw [he,zero_mul])⟩

theorem unitCoeff_apply (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (k : κ) (w : Label a b) :
    unitCoeff τ Δ c k w = c k w * ((τ.val ^ Δ)^w.val.length)⁻¹ := rfl

theorem unitCoeff_support (Δ : ℝ) (c : κ → Label a b →₀ ℝ) (k : κ) :
    (unitCoeff τ Δ c k).support = (c k).support := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cut
end
