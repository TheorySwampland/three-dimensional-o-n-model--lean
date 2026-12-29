module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Charge.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Length
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Cover one intact target at a radius below the mass cutoff. The two
labels in the entrance estimate are rejoined on the same free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock

open Filter
open scoped Topology InnerProductSpace

open NonGaussian NonGaussian.Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Length.Arrival
open Newton.Contact (Roots)
open Current.Twist.Row
open Current.Twist.Row.Aperture.Time (clear_small step_out place_inside)
open Critical (mem_box_norm)
open Critical.Cut (box_subset)
open Scaling.Record.Contact (clock)
open scoped ENNReal Classical

variable {β : Band} {N i j l L t R : ℕ} {a b : ↥(box N)} {z u : Site}
    {q : ↥(box N) → ℝ} {K C U k e c η F : ℝ}

local notation "ν" => XY.freeState β
abbrev graph (β : Band) (N : ℕ) := freeGraph (in_band β.property).1.le (box N)
local notation "G" => graph β N

def Square (β : Band) (N L i : ℕ) (C : ℝ) : Prop :=
  ∀ q z, Linear.Clear (N := N) q z (L * 2^i) → ∀ a b,
    ¬cube z (L*2^i) a → ¬cube z (L*2^i) b →
      (Length.Arrival.visit (graph β N) q a b (cube z (2^i))).toReal ^ 2 * clock (XY.freeState β) i ≤
        C * (Length.Arrival.visit (graph β N) q a b (cube z (L*2^i))).toReal *
          Label.diagonal (graph β N) q (box (3*2^i)) (place N z) a b

private theorem after (hq : Linear.Clear q z R)
    {r : ↥(box N) → ℝ} (he : Entered G q (cube z R) a r) :
    Linear.Clear r z R :=
  ⟨he.nonnegative,he.decrease.trans hq.upper,hq.room,
    fun _ hx => (he.intact _ hx).trans (hq.intact _ hx)⟩

private theorem scale (he : 0 < e) (hc : 0 < c)
    (hd : c * Threshold.boxDensity ν (2^j) ≤ g β j) (hij : i ≤ j) :
    e * Weak.level β (2^j)^2 ≤ (e/c) * g β i := by
  have hb := in_band β.property
  have hm : g β j ≤ g β i :=
    (free_regular hb).axial_antitone (Nat.pow_le_pow_right (by decide) hij)
  rw [Weak.level_sq hb]
  have hs := mul_le_mul_of_nonneg_left (hd.trans hm) (div_pos he hc).le
  rw [← mul_assoc,div_mul_cancel₀ _ hc.ne'] at hs
  exact hs

theorem square (hl : 4 ≤ l) (hK : 0 ≤ K)
    (hr : Linear.Root (in_band β.property).1.le K N l i)
    {B : ℕ} (hB : l+8 ≤ B) (hij : 2^j = B*2^i)
    (hL : 12 ≤ L) (he : 0 < e) (hc : 0 < c)
    (hd : c * Threshold.boxDensity ν (2^j) ≤ g β j)
    (hU : e/c * Linear.price K B ^ 2 ≤ U)
    (hk : k ≤ U) (hk' : 16*k^2 ≤ U)
    (hw : ∀ (q : ↥(box N) → ℝ) (z : Site), Linear.Clear q z (L*2^j) →
      Label.Diagonal.Local G q (box (3*2^j)) (place N z)
        (Jump.tile (2*2^j) 0) k (e * Weak.level β (2^j)^2) (leg β j)) :
    Square β N L j (2*U^3*Label.Diagonal.cost k) := by
  intro q z hq a b ha hb
  have h₁ := Nat.mul_le_mul_right (2^j) hL
  have h₂ : 1 ≤ (2:ℕ)^j := one_le_pow₀ one_le_two
  have hs := Current.Twist.Row.Aperture.Time.local_rejoin (hw q z hq) hq.nonneg
    (by positivity) (Jump.tile_size (one_le_pow₀ one_le_two : 1 ≤ (2:ℕ)^j)).1 ha
    (B := cube z (2^j)) (fun _ h => box_subset (by omega) h)
    (place_inside hq (by omega : 3*2^j ≤ L*2^j))
    hk hk' (fun _ r h => hw r z (after hq h)) (b := b)
  have hi : i ≤ j := (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < B)).trans_eq hij.symm)
  have ht : 10*2^j+1 ≤ L*2^j := by omega
  rw [clock,← show (↑((2:ℕ)^j):ℝ) = 2^j by norm_num]
  apply hs
  intro w r h
  obtain ⟨v,hv,hw'⟩ := h.adjacent
  have hf := hr.product_bound (in_band β.property) hK hl (show 1 ≤ B by omega)
    ((Nat.mul_le_mul_right _ hB).trans_eq hij.symm) hij.le
    (clear_small (after hq h) (by omega)) (step_out ht hv (Linear.step_norm hw'))
    (show ¬cube z (10*2^j) b from fun h => hb (box_subset (by omega) h))
  refine (mul_le_mul_of_nonneg_left (scale he hc hd hi) ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hf (div_pos he hc).le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hU (product_nonneg ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Clock
end
