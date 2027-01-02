module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reserve enough lattice distance at half depth for both the template legs and the common initial annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

open Survey (thickness)
open Relay.Layout (Placed size)
open Density.Outward (Place)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)
variable {C d r n₀ : ℕ}

theorem polynomial (hm : 1 < width m) {p : ℝ} (hp : 0 < p)
    (hC : 1 ≤ C) (B r : ℕ) :
    ∀ᶠ j : ℕ in atTop,
      width m * (B*thickness 4 ((C*j)^r)) ≤ ⌊(width m:ℝ)^(j/2)*p⌋₊ := by
  have h := Survey.fits hp (Nat.one_lt_cast (α := ℝ) |>.mpr hm) (B*(C*3)^(r*4)) (r*4)
  filter_upwards [(Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).eventually h,
    eventually_ge_atTop 2] with j hv hj
  refine le_trans ?_ hv
  have hu : 1 ≤ (C*j)^r := one_le_pow₀ (Nat.mul_pos hC (by omega))
  rw [thickness,thickness,max_eq_right hu,max_eq_right (show 1 ≤ j/2 by omega),
    ← pow_mul,mul_assoc B,← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)) _))

structure Room (F : Frame κ) (m C r n₀ j : ℕ) : Prop where
  width_eq : F.period = (width m:ℝ)
  base : 1 < width m
  multiplier : 1 ≤ C
  level : 1 ≤ r
  lower : n₀ ≤ width m^(j/2)
  large : 25*width m ≤ 2*j
  inner : width m * (32*thickness 4 ((C*(2*j))^r)) ≤ width m^(j/2)
  legs : 16*(width m*(32*thickness 4 (2*C*(2*j)))) ≤
    ⌊F.period^(j/2)*F.ends.unit.val⌋₊

theorem room (h : F.period = (width m:ℝ)) (hC : 1 ≤ C) (hr : 1 ≤ r) (n₀ : ℕ) :
    ∀ᶠ j in atTop, Room F m C r n₀ j := by
  have hm := Nat.one_lt_cast.mp (F.period_gt.trans_eq h)
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hm).comp
    (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  filter_upwards [ht.eventually_ge_atTop n₀,eventually_ge_atTop (25*width m),
    polynomial hm one_pos (show 1 ≤ C*2 by omega) 32 r,
    polynomial hm F.ends.unit.property (show 1 ≤ 2*C*2 by omega) (16*32) 1]
    with j hl hj hu hd
  refine ⟨h,hm,hC,hr,hl,by omega,?_,?_⟩
  · rw [mul_assoc C,mul_one,← Nat.cast_pow,Nat.floor_natCast] at hu
    exact hu
  rw [pow_one,mul_assoc (2*C),mul_assoc 16] at hd
  rw [h,mul_left_comm 16]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
