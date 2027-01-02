module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Bound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At each later arrival keep half the starting depth for the box size. The other powers of the width pay the true depth of the arriving objects. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll

open Finset Turn
open Real (exp log)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Register (Packet size width_real)
open Precision.Circuit
open Draw (Marked)
open scoped Classical
variable {m M i j l : ℕ} {H K k q : ℝ} {p : Marked}
local notation "W" => (width m:ℝ)
set_option maxHeartbeats 900000

open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Roster (Words)
open Regroup (options)
open Letter.Period.Magnetic.Packing (Grid)
variable {B : Type} [Fintype B] {A U X I : Finset Site} {J : Finset (Grid m)}
    (v : ↥(options m (A \ U) p)) (pad : B) (P : Site → Word B m → Law B)
    (Q : Word B m → Law B)

theorem half_depth (h : i ≤ j) (m M : ℕ) (q K : ℝ) (X : Finset Site) :
    envelope m (M+1) q K j X =
      ((width m:ℝ)^(j-i/2))⁻¹ * envelope m M q (K * ((width m:ℝ)^(i/2))⁻¹) j X := by
  have he : ((width m:ℝ)^j)⁻¹ = ((width m:ℝ)^(j-i/2))⁻¹ * ((width m:ℝ)^(i/2))⁻¹ := by
    rw [← mul_inv,← pow_add,Nat.sub_add_cancel (by omega)]
  rw [lower,one_mul,he,envelope,envelope]
  ring

theorem half_scalar (h : i ≤ j) (hp : Packet H p.1)
    (x : Words B (Prune.place J X I p v)) (a : Words B (Transmit.target m U p)) :
    Prune.scalar v pad P Q (envelope m (M+1) q K j) J x a =
      exp (toll m (j-i/2) p * size p.1) *
        Prune.scalar v pad P Q (envelope m M q (K * (W^(i/2))⁻¹) j) J x a := by
  rw [toll_eq hp,Real.exp_mul_natCast,Real.exp_mul_natCast,Real.exp_log (width_real m)]
  have hh : (∏ Y ∈ p.1, envelope m (M+1) q K j Y) =
      ((W^(j-i/2))^p.1.card)⁻¹ * ∏ Y ∈ p.1, envelope m M q (K * (W^(i/2))⁻¹) j Y := by
    simp only [half_depth h,prod_mul_distrib,prod_const,inv_pow]
  rw [Prune.scalar,Prune.scalar,hh,mul_inv_rev,inv_inv]
  split
  · ring
  rw [mul_zero]

theorem half_lower (h : i ≤ j) (hp : Packet H p.1) :
    log W / 2 * ((j:ℝ)*p.1.card) ≤ toll m (j-i/2) p * size p.1 := by
  have hw : 1 ≤ W := by
    exact_mod_cast (show 1 ≤ width m from Stress.Fixed.Construction.Mesh.Root.Block.width_pos m)
  have hh : (j:ℝ) ≤ 2 * ((j-i/2:ℕ):ℝ) := by
    exact_mod_cast (show j ≤ 2*(j-i/2) by omega)
  rw [toll_eq hp]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hh (Real.log_nonneg hw)) (Nat.cast_nonneg (α:=ℝ) p.1.card)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
