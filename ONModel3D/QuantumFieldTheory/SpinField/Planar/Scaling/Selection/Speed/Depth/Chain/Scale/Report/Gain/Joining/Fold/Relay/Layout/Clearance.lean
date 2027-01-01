module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.DistanceBound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Prediction.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Simultaneous independent boxes for the insertion and the actual
outer legs. The active radii need not agree, and the leg centers need
not come from a common rounding grid. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Zone

open Critical Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open QFTInfra.Foundation (Point radius)
open Magnetic.Word.Geometry (Spaced)
open scoped Classical

variable {m N j L n a d w : ℕ} {p z u : Site} {R ρ τ r : Spacing} {ε : ℝ}
    {x y : Point 2} (h : Zone m N j p R ρ τ r)

include h

theorem clear_pair (hx : Near L p ρ r x z) (hy : Near L p ρ r y u)
    (hs : 64*ρ.val ≤ ε) (he : ε+ε < radius (x-y))
    (ha : (a:ℝ) ≤ 2*ρ.val*r.val*width L) (hd : (d:ℝ) ≤ 2*ρ.val*r.val*width L) :
    4*(a:ℝ)+4*(d:ℝ)+2 < dist z u := by
  have hw := Nat.one_le_cast (α := ℝ) |>.mpr (width_pos L)
  have hw₀ := zero_lt_one.trans_le hw
  have ht : ε+ε < 2*dist x y := by
    rw [dist_eq_norm]
    exact he.trans_le (Collision.Ring.radius_le_two_norm _)
  linarith only [ha,hd,hx.pair hy,hw,mul_le_mul_of_nonneg_right h.ample hw₀.le,
    mul_lt_mul_of_pos_right ht (mul_pos r.property hw₀),
    mul_le_mul_of_nonneg_right hs (mul_nonneg r.property.le hw₀.le)]

theorem clear_center (hx : Near L p ρ r x z) (he : 1 < radius x)
    (hw : (w:ℝ) ≤ width L*(R.val*r.val))
    (ha : (a:ℝ) ≤ 2*ρ.val*r.val*width L) :
    4*(w:ℝ)+4*(a:ℝ)+2 < dist (center 0 L p) z := by
  have hp := Nat.one_le_cast (α := ℝ) |>.mpr (width_pos L)
  have hp₀ := zero_lt_one.trans_le hp
  have ht : 1 < 2*‖x‖ := he.trans_le (Collision.Ring.radius_le_two_norm x)
  linarith only [ha,hw,hx.lower,hp,mul_le_mul_of_nonneg_right h.ample hp₀.le,
    mul_lt_mul_of_pos_right ht (mul_pos r.property hp₀),
    mul_le_mul_of_nonneg_right h.thick hp₀.le,
    mul_le_mul_of_nonneg_right h.small (mul_nonneg r.property.le hp₀.le)]

theorem clear {X : Fin n → Point 2} {Z : Fin n → Site} {d : Fin n → ℕ}
    (hs : 64*ρ.val ≤ ε) (he : Spaced ε X)
    (ho : ∀ i, 1 < radius (X i)) (hx : ∀ i, Near L p ρ r (X i) (Z i))
    (hw : 0 < w) (hu : (w:ℝ) ≤ width L*(R.val*r.val))
    (hd : ∀ i, 0 < d i) (ha : ∀ i, (d i:ℝ) ≤ 2*ρ.val*r.val*width L) :
    Thermal.Dose.Prediction.Clear
      (fun i : Option (Fin n) => i.elim (center 0 L p) Z)
      (fun i => i.elim w d) Finset.univ := by
  intro i _
  constructor
  · cases i with
    | none => exact hw
    | some i => exact hd i
  intro k hik
  rcases i with _|i <;> rcases k with _|k
  · exact (hik rfl).elim
  · exact h.clear_center (hx k) (ho k) hu (ha k)
  · change 4*(d i:ℝ)+4*(w:ℝ)+2 < dist (Z i) (center 0 L p)
    rw [dist_comm,add_comm (4*(d i:ℝ))]
    exact h.clear_center (hx i) (ho i) hu (ha i)
  · exact h.clear_pair (hx i) (hx k) hs (he i k (fun h => hik (congrArg some h))) (ha i) (ha k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Zone
