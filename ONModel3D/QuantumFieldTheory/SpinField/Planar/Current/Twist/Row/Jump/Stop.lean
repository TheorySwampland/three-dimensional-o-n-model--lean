module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Sieve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump.Gain

/-! Uniform cost at a common stop. The conditional bound takes the
ordinary upper comparison and the two clock consequences as inputs.
It includes every site of every selected translated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump

open Scaling.Thermal Scaling.Thermal.Length Critical StatisticalMechanics.PhaseDiagram
open Scaling.Thermal.Length.Weak (level level_sq)
open Scaling.Thermal.Length.Weak.Lower (bad)
open Scaling.Thermal.Length.Weak.Loss (damage)
open NonGaussian (betaChi)
open NonGaussian.Bridge (response response_nonneg)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (P : Site → I)
    {β c C : ℝ} {s t : ℕ} {Z : Finset Site} {w : Site → ℝ}

structure Clock (p : Site → I → ℝ) (Z : Finset Site) (β c : ℝ) (s t : ℕ) : Prop where
  damage_le : ∀ z ∈ Z, damage G (p z) (tile t z) P q / ((tile t z).card:ℝ)^2 ≤
    2 * level β s^2
  bad_le : ∀ z ∈ Z, 2*((bad G q P (tile t z) s (c * X β s)).card:ℝ)*(s:ℝ)^2 ≤
    (tile t z).card * (t:ℝ)^2

variable {p : Site → I → ℝ}

theorem stop (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 1 ≤ t) (hs : 6*t ≤ s)
    (hc : 0 < c) (hC : 1 ≤ C) (hq : 0 ≤ q) (hr : full G q P β s)
    (hz : Z ⊆ box (2*s)) (hw : ∀ z ∈ Z, 0 ≤ w z)
    (hl : ∀ z ∈ Z, w z ≤ ((box (3*t)).card:ℝ)⁻¹)
    (hw' : (∑ z ∈ Z, w z) ≤ C*((s:ℝ)/t)) (hp : Clock G q P p Z β c s t) (y : I) :
    charge Z w G P (box (3*s)) P (tile t) p q y ≤
      (price c C * ((s:ℝ)/t)^(2/3:ℝ) * ((box (3*t)).card:ℝ)^2 * level β t^2) *
        ∑ v ∈ box (3*s), response G q y (P v) := by
  let m := c * X β s
  let A := kept G q P s m (box (3*s))
  let U := fun z => kept G q P s m (tile t z)
  let n : ℝ := (box (3*t)).card
  have hi : t ≤ s := by omega
  have hv := positive hβ s
  have hx := positive hβ t
  have hf : 0 ≤ fee (343*C) := fee_nonneg (by positivity)
  have hs' := slidingConstant_pos
  have hd : ∀ z ∈ Z, U z ⊆ tile t z := fun z _ => kept_sub G q P s m (tile t z)
  have ha : A ⊆ box (3*s) := kept_sub G q P s m _
  have hu : ∀ z ∈ Z, U z ⊆ A := fun _ h =>
    kept_mono G q P (tile_subset hs (hz h)) s m
  have hn : 0 < n := (pow_pos (Nat.cast_pos.mpr ht) 3).trans_le (tile_size ht).1
  have h₀ : ∀ z ∈ Z, ((U z).card:ℝ) ≤ n := by
    intro z h
    exact (Nat.cast_le.mpr (Finset.card_le_card (hd z h))).trans_eq (by rw [tile_card])
  have h₁ : ∀ z ∈ Z, ∀ i ∈ tile t z,
      ∑ j ∈ tile t z, response G q (P i) (P j) ≤ 72 * slidingConstant * level β t^2 * n := by
    intro z h i h₁
    have he := tile_subset hs (hz h)
    rw [level_sq hβ,show n = ((tile t z).card:ℝ) by rw [tile_card]]
    exact upper G q P hβ ht (by rw [tile_card]; exact (tile_size ht).1)
      (fun _ h => mem_tile.mp h) (fun i h j k => hr i (he h) j (he k)) i h₁
  have h₂ : ∀ z ∈ Z, damage G (p z) (tile t z) P q +
      2 * ((tile t z \ U z).card:ℝ) * (72 * slidingConstant * level β t^2 * n) ≤
        budget β n s t := by
    intro z h
    rw [show (tile t z \ U z) = bad G q P (tile t z) s m from discarded G q P s m _]
    exact expense hβ ht hi hn (by simpa only [tile_card] using hp.damage_le z h)
      (by simpa only [tile_card] using hp.bad_le z h)
  have h₃ := loaded_row G q P hβ ht hi hC hr ha hu hd hw hl hw'
  have h₄ : ∀ i ∈ A, m ≤ ∑ v ∈ box (3*s), response G q (P i) (P v) :=
    fun _ h => (Finset.mem_filter.mp h).2
  have h₅ := full_row G q P hβ (ht.trans hi) hr
  exact (stopped_charge Z U w G P (box (3*s)) P (tile t) p q y hq
    (mul_pos hc hv) (by positivity) hn.le (by positivity) hw hu hd h₀ h₁ h₄
    (fun i h => h₅ i (ha h)) h₃ h₂).trans
      (mul_le_mul_of_nonneg_right (cost hβ ht hi hc (zero_le_one.trans hC) (tile_size ht).1 hw')
        (Finset.sum_nonneg fun _ _ => response_nonneg ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Jump
end
