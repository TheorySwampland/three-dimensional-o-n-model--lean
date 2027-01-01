module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Zone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single polynomial lower bound resolves both the report wall and
the smaller sensor around each template leg. The second rounding is
made after the common leg unit has been rounded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

def diameter (ρ τ r : Spacing) := ⌊ρ.val*height τ r⌋₊

variable {m N j : ℕ} {p : Site} {R ρ τ r : Spacing}

theorem diameter_le (ρ τ r : Spacing) :
    (diameter ρ τ r:ℝ) ≤ ρ.val*τ.val*r.val := by
  rw [mul_assoc]
  exact (Nat.floor_le (mul_nonneg ρ.property.le (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (height_le ..) ρ.property.le)

namespace Zone

variable (h : Zone m N j p R ρ τ r)

include h

theorem leg_room : TreeJet.Layout.Room m (j^N) (diameter ρ τ r) := by
  refine ⟨h.base,Nat.le_floor ?_⟩
  rw [TreeJet.Layout.thickness_eq N h.positive,Nat.mul_comm N]
  push_cast
  have ht := mul_le_mul_of_nonneg_left (le_height τ r).le ρ.property.le
  have hu : (1:ℝ) ≤ width m * (j:ℝ)^(4*N) :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (width_pos _))
      (one_le_pow₀ (Nat.one_le_cast.mpr h.positive))
  linarith only [ht,hu,h.lower,h.unit_le]

theorem placed : Placed m N j (height R r) p := by
  refine ⟨h.exponent,h.large,⟨h.base,h.leg_room.fits.trans ?_⟩,?_⟩
  · exact Nat.floor_mono (le_trans
      (mul_le_mul_of_nonneg_left (height_le τ r) ρ.property.le)
      (by rw [← mul_assoc]; linarith only [h.thin,h.thick,h.ample]))
  exact (add_le_add le_rfl ((height_le R r).trans
    (mul_le_mul_of_nonneg_right (show R.val ≤ 6 by linarith only [h.small]) r.property.le))).trans h.upper

theorem inserted : 8*j^2 ≤ height R r := by
  apply Nat.le_floor
  push_cast
  have hN := h.exponent
  have he : (j:ℝ)^2 ≤ j^(4*N) :=
    pow_le_pow_right₀ (Nat.one_le_cast.mpr h.positive) (by omega)
  have hm := le_mul_of_one_le_left (pow_nonneg (Nat.cast_nonneg (α := ℝ) j) (4*N))
    (Nat.one_le_cast.mpr (width_pos m))
  linarith only [he,hm,h.lower,h.thin,h.thick,h.ample]

theorem radial : 4 ≤ R.val*r.val := by linarith only [h.ample,h.thick]

end Zone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
end
