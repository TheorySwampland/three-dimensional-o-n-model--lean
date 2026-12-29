module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Triangle.Long
import Mathlib.Tactic.Linarith

/-! Two pairs of columns at a single angular resolution and aspect ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Filter StatisticalMechanics
open Balance.Heat.Board.Time (interval)
open Balance.Joint.Column (Rank)
open Balance.Joint.Column.Layer (layer)

def charge (R m b : ℕ+) (L : ℕ) (K ε : ℝ) : ℝ :=
  Real.exp (m.val*(L:ℝ)*(2*b+2*b : ℕ+).val*Flat.pressure + K*(2*b+2*b : ℕ+).val+ε*R.val)

theorem charge_pos (R m b : ℕ+) (L : ℕ) (K ε : ℝ) : 0 < charge R m b L K ε :=
  Real.exp_pos _

theorem long (q : ℕ) (hq : 2 ≤ q) :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b : ℕ+) (L g : ℕ),
        2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ a.val → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
        Even d.val → Even a.val → Even (d.val-g-1) →
        2*R.val ≤ d.val-g-1 → L = q*d.val-g →
        ∀ᶠ n in atTop,
          Rank (interval (layer n d (length (alternate b b))) L) (charge R d b L K ε) ∧
          Rank (interval (layer n a (length (alternate b b))) L) (charge R a b L K ε) := by
  obtain ⟨K,hK,h⟩ := Triangle.rank q hq
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h (show 0 < 4*C by positivity) hε] with R hR d a b L g hd hD ha hA
    hb hB ed ea et ht hl
  have hsmall : C*R.val ≤ 4*C*R.val :=
    mul_le_mul_of_nonneg_right (by linarith only [hC]) (Nat.cast_nonneg _)
  have hwide : R ≤ 2*b+2*b := by
    change R.val ≤ b.val at hb
    change R.val ≤ 2*b.val+2*b.val
    omega
  have hhigh : ((2*b+2*b : ℕ+).val:ℝ) ≤ 4*C*R.val := by
    change ((2*b.val+2*b.val : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [hB]
  subst L
  rw [length_alternate]
  exact (hR d d _ g ed ed et hd (hD.trans hsmall) hd (hD.trans hsmall) ht hwide hhigh).and
    (hR a d _ g ea ed et ha (hA.trans hsmall) hd (hD.trans hsmall) ht hwide hhigh)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
