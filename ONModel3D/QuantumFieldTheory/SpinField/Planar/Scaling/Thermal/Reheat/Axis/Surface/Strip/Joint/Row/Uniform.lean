module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Triangle.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform thermal column bounds for the finite range of repeat counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row

open _root_.Matrix
open Equator.Loop.Time.Light.Slab
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Joint
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length)
open Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four)
open scoped Classical Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active surface innerLabels outerLabels)
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (gluing)
open Planar.Recovery.Plane.Pressure.Thermal.Joint (length_alternate pairing ports)
open Filter StatisticalMechanics

set_option synthInstance.maxSize 2048

open Planar.Recovery.Plane.Balance.Heat.Board.Time (interval)
open Planar.Recovery.Plane.Balance.Joint.Column (Rank)

def charge (R m b : ℕ+) (L : ℕ) (K ε : ℝ) : ℝ :=
  Real.exp (m.val*(L:ℝ)*(2*b+2*b : ℕ+).val*Strip.Flat.pressure β + K*(2*b+2*b : ℕ+).val+ε*R.val)

theorem charge_pos (R m b : ℕ+) (L : ℕ) (K ε : ℝ) : 0 < charge β R m b L K ε :=
  Real.exp_pos _

theorem long (q : ℕ) (hq : 2 ≤ q) :
    ∃ K ≥ (0:ℝ), ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b : ℕ+) (L g : ℕ),
        2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ a.val → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
        Even d.val → Even a.val → Even (d.val-g-1) →
        2*R.val ≤ d.val-g-1 → L = q*d.val-g →
        ∀ᶠ n in atTop,
          Rank (interval (Strip.Column.Layer.layer β n d (length (alternate b b))) L) (charge β R d b L K ε) ∧
          Rank (interval (Strip.Column.Layer.layer β n a (length (alternate b b))) L) (charge β R a b L K ε) := by
  obtain ⟨K,hK,h⟩ := Triangle.rank q hq
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [h (show 0 < 4*C by positivity) hε] with R hR β d a b L g hd hD ha hA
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
  exact (hR β d d _ g ed ed et hd (hD.trans hsmall) hd (hD.trans hsmall) ht hwide hhigh).and
    (hR β a d _ g ea ed et ha (hA.trans hsmall) hd (hD.trans hsmall) ht hwide hhigh)

theorem uniform :
    ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (β : Length.Band) (d a b : ℕ+) (q L g : ℕ),
        2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ a.val → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
        Even d.val → Even a.val → Even (d.val-g-1) →
        2*R.val ≤ d.val-g-1 → 2 ≤ q → (q:ℝ) ≤ C → L = q*d.val-g →
        ∀ᶠ n in atTop,
          Rank (interval (Strip.Column.Layer.layer β n d (length (alternate b b))) L) (charge β R d b L (K q) ε) ∧
          Rank (interval (Strip.Column.Layer.layer β n a (length (alternate b b))) L) (charge β R a b L (K q) ε) := by
  choose K hK h using fun q : ℕ => long (max 2 q) (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [(eventually_all_finset (Finset.range (⌈C⌉₊+1))).mpr
      (fun q _ => h q hC hε)] with R hR β d a b q L g hd hD ha hA hb hB ed ea et ht hq hq' hl
  have hmem : q ∈ Finset.range (⌈C⌉₊+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by exact_mod_cast hq'.trans (Nat.le_ceil C))
  exact hR q hmem β d a b L g hd hD ha hA hb hB ed ea et ht (by rwa [max_eq_right hq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Row
end
