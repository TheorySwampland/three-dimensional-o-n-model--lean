module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Cover

/-! Sum the translated small-box tests and then let the field
strength tend to infinity. The graph and temperature stay fixed
during both steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open Critical StatisticalMechanics.PhaseDiagram Filter NonGaussian NonGaussian.Bridge Arrival
open Ring.Patch (fixed magnet tendsto_magnet)
open NonGaussian (betaChi)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {g : Bridge.Graph V E} {p : V → Site} {P : Site → V} {x : V} {S : Finset V}
    {β H K : ℝ} {L s D r : ℕ}

def cost (K : ℝ) (L : ℕ) : ℝ :=
  let B := 2*(L+4)
  ((↑(3*B : ℕ) : ℝ)^3) * ((B:ℝ)^3 * K)

/-- The common hard-end estimate at one admissible smaller scale. -/
theorem Local.estimate (h : Local g p x S s) (ha : Arm g p S β H s)
    (hh : Hit g p P x S β K L s)
    (hb : β ∈ Set.Ioc 0 betaChi) (hH : 1 ≤ H) (hK : 0 ≤ K) (hL : 10 ≤ L)
    (hr : 1 ≤ r) (hl : (L+4)*r ≤ s) (hu : s ≤ 2*(L+4)*r) (hd : 3*s ≤ D)
    (hv : H * level β s ≤ level β r) :
    fixed g x S * Wire.weight β s ≤
      cost K L * ∑ y ∈ box D, response g 1 x (P y) := by
  let B := 2*(L+4)
  let R := ∑ y ∈ box D, response g 1 x (P y)
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => response_nonneg ..
  have hs : 1 ≤ s := by nlinarith
  have h₁ : level β s ≤ level β r :=
    (le_mul_of_one_le_left (level_pos hb hs).le hH).trans hv
  have hw := level_weight hb hr hs hu h₁
  have hc : 0 < ((box r).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hcard : ((collar L s r).card : ℝ) ≤ (↑(3*B : ℕ) : ℝ)^3 * (box r).card := by
    refine (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
      (Linear.volume (by unfold B; omega) ?_)
    rw [mul_assoc]
    exact Nat.mul_le_mul_left 3 hu
  refine le_of_tendsto ((tendsto_magnet g x S).mul_const _) ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← response_ghost _ _ ht, cost, mul_assoc ((↑(3*B : ℕ) : ℝ)^3)]
  refine cover_bound _ zero_le_one (box r) (collar L s r) (fun z => target p z r)
    hc hcard (Real.sqrt_nonneg _) (mul_nonneg (by positivity) hR) (fun _ hw => h.cover hr hl hw) ?_
  intro z hz
  have hr' := hh.at_level hb hr hl hz ht (ha.local_bound hL hu hz hv ht)
  refine (mul_le_mul_of_nonneg_left hw ENNReal.toReal_nonneg).trans ?_
  rw [mul_left_comm, mul_assoc ((B:ℝ)^3)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact hr'.trans (mul_le_mul_of_nonneg_left (row_shift hz hd) hK)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
