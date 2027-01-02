module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Depth.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Scalar
import Mathlib.Tactic.Ring

/-! The larger physical exponent contracts the actual charge by exactly the excess powers of the inverse width per object per level. The identity includes padded corrections and zero branches. -/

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

theorem lower (m M l i : ℕ) (q K : ℝ) (X : Finset Site) :
    envelope m (M+l) q K i X = ((width m:ℝ)^(l*i))⁻¹ * envelope m M q K i X := by
  rw [envelope,envelope,pow_add,mul_inv_rev,mul_pow,inv_pow,← pow_mul (width m:ℝ) l i]
  ring

theorem scalar (hp : Packet H p.1) (x : Words B (Prune.place J X I p v))
    (a : Words B (Transmit.target m U p)) :
    Prune.scalar v pad P Q (envelope m (M+l) q K i) J x a =
      exp (toll m (l*i) p * size p.1) * Prune.scalar v pad P Q (envelope m M q K i) J x a := by
  rw [toll_eq hp,Real.exp_mul_natCast,Real.exp_mul_natCast,Real.exp_log (width_real m)]
  have hh : (∏ Y ∈ p.1, envelope m (M+l) q K i Y) =
      ((W^(l*i))^p.1.card)⁻¹ * ∏ Y ∈ p.1, envelope m M q K i Y := by
    simp only [lower,prod_mul_distrib,prod_const,inv_pow]
  rw [Prune.scalar,Prune.scalar,hh,mul_inv_rev,inv_inv]
  split
  · ring
  rw [mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Toll
end
