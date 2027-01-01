module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Room
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Enclose all reachable supports by one radius, uniformly over the first quarter of the layers. -/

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

def padding (m : ℕ) (H : ℝ) (k : ℕ) : ℝ :=
  radius m H k + (m:ℝ) + (k+1:ℝ)*H + 1

def envelope (m : ℕ) (H : ℝ) (k n : ℕ) := padding m H k * (width m:ℝ)^n

theorem envelope_bounds (g : Geometry m H r u δ) (k n : ℕ) :
    (radius m H k:ℝ) + m ≤ envelope m H k n ∧
    (k+1:ℝ)*H ≤ envelope m H k n ∧
    inside (Translation.window n) (envelope m H k n) := by
  have hh := g.positive
  have hb : 2 ≤ base := by linarith only [g.broad]
  have ha : 1 ≤ padding m H k :=
    le_add_of_nonneg_left (by positivity : 0 ≤ (radius m H k:ℝ) + m + (k+1:ℝ)*H)
  have hp := le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_pow₀ (one_le_two.trans hb) (n := n))
  refine ⟨le_trans ?_ hp,le_trans ?_ hp,fun i hi => ?_⟩
  · unfold padding
    exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right zero_le_one)
  · unfold padding
    exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right zero_le_one)
  have h := Critical.mem_box_norm.mp hi
  rw [Translation.radius,Nat.cast_pow,Nat.cast_ofNat] at h
  exact (h.trans (pow_le_pow_left₀ zero_le_two hb n)).trans (le_mul_of_one_le_left (by positivity) ha)

def extent (m : ℕ) (H : ℝ) (k n : ℕ) : ℝ :=
  width m * envelope m H k n + radius m H k

theorem extent_bound (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ j ≤ N/4+1,
      base^j * extent m H k n ≤ base^(N/2) := by
  have hb : 1 < base := by linarith only [g.broad]
  have hd : Tendsto (fun N : ℕ => N/16) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop (16*i)).mono fun _ h => by omega
  have ht := (tendsto_pow_atTop_atTop_of_one_lt hb).comp hd
  filter_upwards [ht.eventually (eventually_ge_atTop (base*padding m H k + radius m H k)),
    eventually_ge_atTop 32] with N hN hl n hn j hj
  have h : extent m H k n ≤ base^(N/16)*base^n := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hN (by positivity : 0 ≤ base^n))
    rw [extent,envelope,add_mul,mul_assoc]
    exact add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hb.le))
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ hb.le (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
