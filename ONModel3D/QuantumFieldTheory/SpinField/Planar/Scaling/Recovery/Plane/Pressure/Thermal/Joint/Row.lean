module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Short
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A common face weight for the short inner cylinder and the entire extended exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Filter StatisticalMechanics
open Real (exp log)

private theorem price_bound {Z V L K M b g ε R : ℝ}
    (hZ : 0 < Z) (he : |log Z - V| ≤ ε/25*R)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hL : L = 64*K*b+2*M*g+22*(ε/25)*R) :
    Z^2 * exp (L + ε/25*R) ≤ exp (2*V + (64*K+2*M)*(b+g) + ε*R) := by
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_pow,Real.log_exp]
  push_cast
  linarith only [(abs_le.mp he).2,hL,mul_nonneg hK hg,mul_nonneg hM hb]

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000 in
theorem estimate : Estimate := by
  obtain ⟨K,M,hK,hM,h⟩ := short
  refine ⟨fun q => 64*K q+2*M,fun q =>
    add_nonneg (mul_nonneg (by norm_num) (hK q)) (mul_nonneg zero_le_two hM),?_⟩
  intro C ε hC hε
  have he : 0 < ε/25 := by positivity
  obtain ⟨_,_,hp⟩ := Thermal.Pillow.bound
  filter_upwards [h hC he,Stretch.estimate hC he,hp hC he] with R hs hx ht d a b u v t q L g
    hd hD ha hA hb hB hu hU hv hV h₀ hT ed ea eb hbu hbv hq hl ho htime hcut hL hg
  have hd' : R ≤ d := show R.val ≤ d.val by omega
  have ha' : R ≤ a := show R.val ≤ a.val by omega
  filter_upwards [hs d a b t q L g hd hD ha hA hb hB h₀ hT ed ea eb hq hl ho htime hcut hL hg,
    hx d a b u v t hd' hD ha' hA hb hB hu hU hv hV h₀ hT hbu hbv,
    ht d a u v t hd' hD ha' hA hu hU hv hV h₀ hT] with n hn hx' ht'
  obtain ⟨w,hw,hwc⟩ := hn
  refine ⟨w,hw,?_⟩
  intro a' c'
  let X := 64*K q*b.val+2*M*g+22*(ε/25)*R.val
  have hbnd := (hx' L g htime w X hwc a' c').2
  have hh := price_bound (L := X) (K := K q) (M := M) (b := b.val) (g := g)
    (ε := ε) (R := R.val) (Flat.Z_pos n t (2*d+2*a) (2*u+2*v)) ht'.2.2.1 (hK q) hM (Nat.cast_nonneg _) (Nat.cast_nonneg _) rfl
  dsimp only
  rw [mul_right_comm]
  have hc := hbnd.trans hh
  simpa only [mul_assoc] using hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
