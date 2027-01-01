module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf

/-! Changing the finest radius multiplies all exterior measurements by the same character. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Mark
open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Print (Character)
open scoped Classical

namespace Wall

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    {F : Frame κ} {O : Family} {g : Sphere} {L : Space J →ₗ[J] J}
    {χ : ℝ → J} (hf : Fit F) (hs : Similar L)
    (hχ : Character χ) (hu : ∀ τ : Spacing, Center L τ (χ τ.val⁻¹))

variable (N : Tuning κ)

omit [Algebra ℝ J] in
include hχ in
theorem token_unit (F : Frame κ) (g : Sphere) (n : ℕ) :
    χ F.ratio.val^n * χ (resize (F.finer N.soft) (F.sink n g)).2.val =
      χ (F.finer N.soft).val * χ g.2.val := by
  change _ * χ ((F.finer N.soft).val * (Room.bottom F.ratio g n).2.val) = _
  rw [← hχ.pow F.ratio.property,Room.bottom_val,
    ← hχ.mul _ (pow_pos F.ratio.property _) _ (mul_pos (F.finer _).property
      (mul_pos (inv_pos.mpr (pow_pos F.ratio.property _)) g.2.property)),
    mul_left_comm,mul_inv_cancel_left₀ (pow_ne_zero _ F.ratio.property.ne'),
    hχ.mul _ (F.finer _).property _ g.2.property]

omit [Algebra ℝ J] in
include hf hs hχ hu in
theorem reset_leg (hc : Room.ClearAt F O g) (hp : Plain O) (c : Fin 2) (n : ℕ) :
    χ F.ratio.val^n * view L O (word J (Room.leafAt F N (F.sink n g) c)) =
      χ (F.finer N.soft).val * moment L (Annulus.plain (O,g,c)) := by
  change _ * view L O (word J (leaf ((g.1,(resize (F.finer N.soft) (F.sink n g)).2),c))) =
      _ * moment L (join O (leaf ((g.1,g.2),c)))
  rw [← view_word]
  rw [leg hf hs hχ hu hc hp,leg hf hs hχ hu hc hp,← mul_assoc,
    token_unit hχ N, mul_assoc]

omit [Algebra ℝ J] in
include hf hs hχ hu in
theorem match_leg {j : ℕ} (hc : Room.ClearAt F O (F.sink j g)) (hp : Plain O) (c : Fin 2) (n : ℕ) :
    χ F.ratio.val^n * view L O (word J (Room.leafAt F N (F.sink n g) c)) =
      χ F.ratio.val^j * view L O (word J (Room.leafAt F N (F.sink j g) c)) := by
  change _ * view L O (word J (leaf (((F.sink j g).1,
      (resize (F.finer N.soft) (F.sink n g)).2),c))) =
      _ * view L O (word J (leaf (((F.sink j g).1,
      (resize (F.finer N.soft) (F.sink j g)).2),c)))
  rw [leg hf hs hχ hu hc hp,leg hf hs hχ hu hc hp,← mul_assoc,← mul_assoc,
    token_unit hχ N,token_unit hχ N]

end Wall

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
