module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Tax
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Apply the single-defect chessboard bound to the actual aperture
of a fitted layout. The four-hole price uses the inverse weight and
the same positive time period as the normalized trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Quiet.Defect

open Filter Matrix UniqueCFT.Entropy
open Average.Defect (Layout)
open Average.Defect.Tax (side top geometry)
open Duality
open Recovery.Plane
open Recovery.Plane.Balance.Optimize (price)
open Recovery.Plane.Defect
open Light.Slab
open scoped Classical Kronecker Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

private theorem exterior (g : Layout) (a c : ℕ+) (n : ℕ)
    (w : Matrix (Aperture.Face g n) (Aperture.Face g n) ℝ) :
    let V := Aperture.outside g a c n w
    V * Vᵀ = Mark.large g.d a g.u c g.b g.k n w⁻¹ := by
  dsimp only [Aperture.outside]
  rw [Matrix.inv_kronecker]
  rfl

variable {J s₀ C M m : ℕ} {K : ℕ → ℝ} {r : ℝ} {B E : Finset Sweep.Site}

set_option maxHeartbeats 1200000 in
theorem mark (g : Layout) (fit : g.Fits J K s₀ C M r m B E)
    (j : ℕ) (a c : ℕ+) (hd : g.d.val + a.val = 2*2^j*g.s.val)
    (hu : g.u.val + c.val = 2*2^j*g.s.val) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ w : Matrix (Aperture.Face g n) (Aperture.Face g n) ℝ,
      let V := Aperture.outside g a c n w
      let Z₄ := price (Pressure.Thermal.Stretch.outer g.d (side g) g.u (top g) g.b g.gap n) w⁻¹
      (‖V*Vᵀ‖ / ‖Flat.layer n (g.d+a) (g.u+c)‖^(2*(4*g.L)))^4 ≤
        Z₄ / Real.exp (8*(4*(g.L:ℝ))*((g.s.val:ℝ)^2*Flat.pressure-ε)) := by
  have geo := geometry fit
  let k := g.s.val-1
  have hk : k+1 = g.s.val := Nat.sub_add_cancel g.s.pos
  have hx : k+1 = g.d.val + (side g).val := hk.trans geo.width_eq.symm
  have hy : k+1 = g.u.val + (top g).val := hk.trans geo.height_eq.symm
  have he : Even (side g).val :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ (8:ℕ)) geo.side_alignment)
  have hf : Even (top g).val := by
    have ht : (top g).val = g.s.val - g.u.val := by have := geo.height_eq; omega
    rw [ht,even_iff_two_dvd]
    exact dvd_trans (by decide : 2 ∣ (8:ℕ)) (Nat.dvd_sub fit.board_alignment fit.y_alignment)
  have htime : (Mark.span g.b g.k).val = 4*g.L := by
    change 2*g.b+2*(2*g.k+1) = _
    rw [← fit.gap_odd,← geo.period,geo.time_eq]
  have hd' : g.d.val+a.val = 2*2^j*(k+1) := by rwa [hk]
  have hu' : g.u.val+c.val = 2*2^j*(k+1) := by rwa [hk]
  filter_upwards [Mark.eventual j g.b g.k hx hy he hf hd' hu' hε] with n h ntest
  have hn := h ntest⁻¹
  rw [htime,hk,Nat.cast_mul,Nat.cast_ofNat] at hn
  dsimp only
  rw [exterior g a c n ntest,fit.gap_odd]
  exact hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Quiet.Defect
