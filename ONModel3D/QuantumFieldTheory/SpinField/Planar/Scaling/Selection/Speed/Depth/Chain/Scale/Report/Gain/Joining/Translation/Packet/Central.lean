module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Domain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep one child width of slack when inverting a title. This absorbs all compact and extended supports in every generation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

def central (m N j : ℕ) := (width m:ℝ)^(N/2-j) - width m

theorem center_slack (g : Geometry m H r u δ) : (m:ℝ)+54*H ≤ 2*base := by
  have hh : m ≤ width m := by unfold width; omega
  linarith only [Nat.cast_le (α := ℝ) |>.mpr hh,g.wide]

theorem central_child (g : Geometry m H r u δ) (hj : j < N/2)
    (hy : ‖y‖ ≤ central m N (j+1)) (hx : dist x (Block.center 0 m y) ≤ m+54*H) :
    ‖x‖ ≤ central m N j := by
  rw [central] at hy ⊢
  have hn := norm_le_norm_sub_add x (Block.center 0 m y)
  rw [center_norm,← dist_eq_norm] at hn
  rw [show N/2-j = N/2-(j+1)+1 by omega,pow_succ']
  linarith only [hn,hx,center_slack g,mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg (width m)),
    mul_le_mul_of_nonneg_right g.broad (Nat.cast_nonneg (width m))]

theorem central_mono (g : Geometry m H r u δ) (hj : j ≤ n) :
    central m N n ≤ central m N j := by
  unfold central
  exact sub_le_sub (pow_le_pow_right₀ (one_le_two.trans (by linarith only [g.broad] : 2 ≤ base))
    (show N/2-n ≤ N/2-j by omega)) le_rfl

theorem central_contains (g : Geometry m H r u δ) (hN : 8 ≤ N) (hℓ : N ≤ ℓ)
    (hU : Interior m ℓ U) (hj : 1 ≤ j) (hj' : j ≤ N/4+1) :
    contains (U j) (central m N j) := by
  intro x hx
  refine hU j hj (by omega) x (hx.trans ?_)
  have hb : 1 ≤ base := by linarith only [g.broad]
  rw [central,le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  have ha : (8:ℝ) ≤ base^2 :=
    le_trans (by norm_num : (8:ℝ) ≤ 3^2) (pow_le_pow_left₀ (by norm_num) g.broad _)
  refine (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) ha (by norm_num)
    (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ hb (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
