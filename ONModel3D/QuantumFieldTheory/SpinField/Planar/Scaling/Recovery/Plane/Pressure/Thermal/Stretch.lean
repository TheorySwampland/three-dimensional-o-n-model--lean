module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Price
import Mathlib.Tactic.Positivity

/-! Extend the two gaps and then the two occupied rows, keeping the
same face weight. The interior is measured on one physical aperture.
The internal extension can be charged either at the exact transfer
norm or at its bulk pressure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Thermal.Pillow (alternate four)
open Balance.Optimize (D E F G copies twice)
open _root_.Matrix
open scoped Classical Kronecker

set_option synthInstance.maxSize 2048

open Balance.Heat.Board.Pillow.Tile (duration)
open Filter StatisticalMechanics
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Matrix.Norms.L2Operator

private theorem compare {A B D S W X Y Z α β E : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hs : W = S^4) (hY : Y ≤ A*B*X)
    (hx : W*X ≤ Z^2*Real.exp α)
    (hz : A*B*D*Z^2 ≤ E^2*Real.exp β) :
    S^4*D*Y ≤ E^2*Real.exp (α + β) := by
  have hw : 0 ≤ S^4 := by positivity
  calc
    _ ≤ S^4*D*(A*B*X) := mul_le_mul_of_nonneg_left hY (mul_nonneg hw hD)
    _ = A*B*D*(W*X) := by rw [hs]; ac_rfl
    _ ≤ A*B*D*(Z^2*Real.exp α) :=
      mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg hA hB) hD)
    _ = A*B*D*Z^2*Real.exp α := (mul_assoc _ _ _).symm
    _ ≤ E^2*Real.exp β*Real.exp α := mul_le_mul_of_nonneg_right hz (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add,add_comm β]

theorem estimate {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ R in Cylinder.Shape.widths, ∀ d a b u v T : ℕ+,
      R ≤ d → d.val ≤ C*R.val → R ≤ a → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R ≤ u → u.val ≤ C*R.val →
      R ≤ v → v.val ≤ C*R.val → R ≤ T → T.val ≤ C*R.val →
      b ≤ u → b ≤ v → ∀ᶠ n in atTop, ∀ L g : ℕ, T.val = 2*L+2*g →
      ∀ (h : Matrix (Active d L n) (Active d L n) ℝ) (X : ℝ),
        Balance.Optimize.price (inner d a b b L g n) h *
          Balance.Optimize.price (outer d a b b L g n) h⁻¹ ≤
          (Flat.Z n T (2*d+2*a) (4*b))^2 * Real.exp X →
      ∀ a' c' : ℕ+,
        let W := Single.value d a' b c' L g n h
        let Y := Balance.Optimize.price (outer d a u v L g n) h⁻¹
        let budget := (Flat.Z n T (2*d+2*a) (2*u+2*v))^2 * Real.exp (X+ε*R.val)
        W^4 * (‖Flat.layer n T (2*d)‖^4)^(u.val-b.val) * Y ≤ budget ∧
        W^4 * Real.exp (8*d.val*((u.val-b.val : ℕ):ℝ)*T.val*Flat.pressure) * Y ≤ budget := by
  filter_upwards [price hC hε,price_outer hC hε] with R hR hR' d a b u v T hd hd' ha ha' hb hb'
    hu hu' hv hv' hT hT' hbu hbv
  filter_upwards [hR d a b u v T hd hd' ha ha' hb hb' hu hu' hv hv' hT hT' hbu hbv,
    hR' d a b u v T hd hd' ha ha' hb hb' hu hu' hv hv' hT hT' hbu hbv] with
    n hn hn' L g ht h X hshort a' c'
  have : NeZero (2*L+2*g) := ⟨by rw [← ht]; exact T.pos.ne'⟩
  have hw := Single.four d a' b c' L g n a b h
  have he := (outer_bound d a b u v L g n h⁻¹ hbu hbv).2
  rw [show duration L g = T from Subtype.ext ht.symm] at he
  exact ⟨compare (by positivity) (by positivity) (by positivity) hw he hshort hn,
    compare (by positivity) (by positivity) (by positivity) hw he hshort hn'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
