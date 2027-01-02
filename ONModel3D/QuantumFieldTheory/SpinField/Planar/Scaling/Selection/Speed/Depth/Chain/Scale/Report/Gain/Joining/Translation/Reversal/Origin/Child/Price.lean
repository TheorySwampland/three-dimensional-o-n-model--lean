module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each switched site is paid either by the first marked support or by the switched unmarked board. The split need not be disjoint from the fixed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child

open Network Network.Flow Finset
open Acceleration.Support (Space)
open Precision.Circuit
open Precision.Circuit.Roster (Words)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop (Course Stock)
open Translation.Packet (packets grid seedRegister seed_current)
open Translation.Attach (starts)
open scoped Classical

variable {κ B : Type} [Fintype B] {F : Frame κ} {u r H δ : ℝ} {m a : ℕ}
    {U V R X Y W : Finset Site} (C : Course F B m a u r H δ)

open Shield.Frontier.Letter (site_budget)
open Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join (Linked)
open Translation.Packet (grid_hit grid_link grid_capacity capacity)
open Translation.Attach (hits_card)
open Real (exp)

local notation "L₀" => grid (C.area 0) C.scheme.geometry.positive.le
local notation "P₀" => starts (L₀) (seedRegister m R) (C.area 0)

theorem outside_count (hX : X ⊆ U \ R) (W : Finset Site) :
    X.card ≤ W.card + (X \ (R ∪ W)).card := by
  refine (card_le_card ?_).trans (card_union_le W (X \ (R ∪ W)))
  intro x hx
  by_cases hw : x ∈ W
  · exact mem_union_left _ hw
  exact mem_union_right _ (mem_sdiff.mpr ⟨hx,fun he =>
    (mem_union.mp he).elim (mem_sdiff.mp (hX hx)).2 hw⟩)

theorem split_price {z θ B₀ β ρ L a : ℝ} (hX : X ⊆ U \ R) (W : Finset Site)
    (hB : 0 ≤ B₀) (hβ : 1 ≤ β) (hρ : 0 < ρ) (h₁ : ρ ≤ 1)
    (hL : 0 ≤ L) (hθ : 0 ≤ θ) (hz : 0 ≤ z) (ht : θ * β ≤ ρ * z)
    (ha : a ≤ L*θ^W.card) :
    B₀ * β^(U ∪ W).card * a * ρ^(X \ (R ∪ W)).card ≤
      B₀ * L * β^U.card * ρ^X.card * z^W.card := by
  let m := (X \ (R ∪ W)).card
  have hs := pow_le_pow_right₀ hβ (card_union_le U W)
  have hp := pow_le_pow_left₀ (mul_nonneg hθ (zero_le_one.trans hβ)) ht W.card
  have hc : ρ^(W.card+m) ≤ ρ^X.card :=
    pow_le_pow_of_le_one hρ.le h₁ (outside_count hX W)
  calc
    _ ≤ B₀ * β^(U ∪ W).card * (L*θ^W.card) * ρ^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by positivity)) (by positivity)
    _ ≤ B₀ * β^(U.card+W.card) * (L*θ^W.card) * ρ^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hB) (by positivity)) (by positivity)
    _ = B₀ * L * β^U.card * (θ*β)^W.card * ρ^m := by rw [pow_add,mul_pow]; ring
    _ ≤ B₀ * L * β^U.card * (ρ*z)^W.card * ρ^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
    _ = B₀ * L * β^U.card * ρ^(W.card+m) * z^W.card := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
      (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Child
end
