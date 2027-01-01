module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The slack at the last comparison layer also covers all sites newly attached along the marked history. -/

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

theorem extent_base (g : Geometry m H r u δ) (k n : ℕ) :
    base ≤ extent m H k n := by
  have hh := g.positive
  have hs : 1 ≤ padding m H k :=
    le_add_of_nonneg_left (by positivity : 0 ≤ (radius m H k:ℝ) + m + (k+1:ℝ)*H)
  have hb : 1 ≤ base := by linarith only [g.broad]
  have he : 1 ≤ envelope m H k n := one_le_mul_of_one_le_of_one_le hs (one_le_pow₀ hb)
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) he)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))

theorem extent_central (g : Geometry m H r u δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ n, 8*n ≤ N → ∀ j ≤ N/4,
      extent m H k n ≤ central m N j := by
  filter_upwards [extent_bound g k] with N hN n hn j hj
  have ht := hN n hn (j+1) (by omega)
  rw [pow_succ,mul_assoc] at ht
  have he := extent_base g k n
  have hc : 0 < base := by linarith only [g.broad]
  have ha : extent m H k n + base ≤ base * extent m H k n := by
    linarith only [mul_le_mul_of_nonneg_right g.broad (hc.le.trans he),he,hc]
  rw [central,le_sub_iff_add_le]
  refine ha.trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos hc j)
  rw [← pow_add,Nat.add_sub_of_le (show j ≤ N/2 by omega)]
  exact ht

theorem contained_choice (g : Geometry m H r u δ) (h : Acceleration.Register.Packet H D)
    (hj : j < N/2) (hu : inside (output m D) (central m N (j+1))) :
    inside (support D) (central m N j) := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨y,hy,hd⟩ := covered (h.connected _ hX) g.positive.le m hx
  exact central_child g hj (hu _ (subset_output m hX hy)) hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
