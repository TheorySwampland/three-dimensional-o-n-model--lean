module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Window
import Mathlib.Tactic.Positivity

/-! Combine the column expansion and the two thermal gaps on the same angular mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Filter StatisticalMechanics

set_option synthInstance.maxSize 1024

def jointCost (R d a b : ℕ+) (L g : ℕ) (K M ε : ℝ) : ℝ :=
  let V : ℝ := (2*d+2*a : ℕ+).val * (2*b+2*b : ℕ+).val
  let u := charge R d b L K ε
  let v := charge R a b L K ε
  Real.exp (2*V*g*Flat.pressure + M*g + ε*R.val) * ((u*u)*(v*v))^2

set_option maxHeartbeats 1200000 in
theorem joint :
    ∃ (K : ℕ → ℝ) (M : ℝ), (∀ q, 0 ≤ K q) ∧ 0 ≤ M ∧
    ∀ {C ε : ℝ}, 0 < C → 0 < ε →
    ∀ᶠ R in Cylinder.Shape.widths, ∀ (d a b : ℕ+) (q L g : ℕ),
      2*R.val ≤ d.val → d.val ≤ C*R.val → 2*R.val ≤ a.val → a.val ≤ C*R.val →
      R ≤ b → b.val ≤ C*R.val → R.val ≤ g → (g:ℝ) ≤ C*R.val →
      Even d.val → Even a.val → Even (d.val-g-1) →
      2*R.val ≤ d.val-g-1 → 2 ≤ q → (q:ℝ) ≤ C → L = q*d.val-g →
      ∀ᶠ n in atTop, Paid n d a b b L g (jointCost R d a b L g (K q) M ε) := by
  obtain ⟨K,hK,h⟩ := uniform
  obtain ⟨M,hM,h'⟩ := window
  refine ⟨K,M,hK,hM,?_⟩
  intro C ε hC hε
  filter_upwards [h hC hε,h' hC hε] with R hR hR' d a b q L g hd hD ha hA hb hB
    hg hG ed ea et ht hq hq' hl
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  filter_upwards [hR d a b q L g hd hD ha hA hb hB ed ea et ht hq hq' hl,
    hR' d a b b g hd' hD ha' hA hb hB hb hB hg hG] with n hn hn'
  let u := charge R d b L (K q) ε
  let v := charge R a b L (K q) ε
  have hu : 0 < u := charge_pos ..
  have hv : 0 < v := charge_pos ..
  have hcost := hn' (u*u*(v*v)) (mul_pos (mul_pos hu hu) (mul_pos hv hv))
  have he := paid n d a b b L (g/4) (g%4)
    (w := jointCost R d a b L g (K q) M ε) hn.1 hn.2 hcost
  rwa [Nat.div_add_mod] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
