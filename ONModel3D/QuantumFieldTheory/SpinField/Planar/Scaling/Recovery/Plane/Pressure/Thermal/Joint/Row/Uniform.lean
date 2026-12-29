module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Long
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform column expansion thresholds for all repeat counts in a fixed aspect window. -/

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

theorem repeat_bound {q L g : ℕ} {d t R : ℕ+} {C : ℝ}
    (hd : 2*R.val ≤ d.val) (ht : t.val ≤ C*R.val)
    (hl : L = q*d.val-g) (hs : t.val = 2*L+2*g) : (q:ℝ) ≤ C := by
  have he : q*R.val ≤ t.val := by
    have : q*R.val ≤ q*d.val := Nat.mul_le_mul_left _ (by omega)
    omega
  have hp : 0 < (R.val:ℝ) := Nat.cast_pos.mpr R.pos
  apply le_of_mul_le_mul_right _ hp
  exact le_trans (by exact_mod_cast he) ht

theorem uniform :
    ∃ K : ℕ → ℝ, (∀ q, 0 ≤ K q) ∧ ∀ {C ε : ℝ}, 0 < C → 0 < ε →
      ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b : ℕ+) (q L g : ℕ),
        2*R.val ≤ d.val → d.val ≤ C*R.val →
        2*R.val ≤ a.val → a.val ≤ C*R.val →
        R ≤ b → b.val ≤ C*R.val →
        Even d.val → Even a.val → Even (d.val-g-1) →
        2*R.val ≤ d.val-g-1 → 2 ≤ q → (q:ℝ) ≤ C → L = q*d.val-g →
        ∀ᶠ n in atTop,
          Rank (interval (layer n d (length (alternate b b))) L) (charge R d b L (K q) ε) ∧
          Rank (interval (layer n a (length (alternate b b))) L) (charge R a b L (K q) ε) := by
  choose K hK h using fun q : ℕ => long (max 2 q) (le_max_left _ _)
  refine ⟨K,hK,?_⟩
  intro C ε hC hε
  filter_upwards [(eventually_all_finset (Finset.range (⌈C⌉₊+1))).mpr
      (fun q _ => h q hC hε)] with R hR d a b q L g hd hD ha hA hb hB ed ea et ht hq hq' hl
  have hmem : q ∈ Finset.range (⌈C⌉₊+1) := by
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by exact_mod_cast hq'.trans (Nat.le_ceil C))
  exact hR q hmem d a b L g hd hD ha hA hb hB ed ea et ht (by rwa [max_eq_right hq])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
