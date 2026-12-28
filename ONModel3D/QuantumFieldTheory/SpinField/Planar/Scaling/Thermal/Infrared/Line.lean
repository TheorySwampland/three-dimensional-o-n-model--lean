module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.History
public import Mathlib.Topology.Order.LiminfLimsup

/-! Inputs to the dyadic iteration. The two limits in (3) are tested on
arbitrary moving rows. The bounds in (6) use a different order of limits. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared

open Filter
open scoped Topology

/-- Fixed-ratio comparison. In particular a zero history forces a zero
pair and a nonpositive next history. -/
def Comparison (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) : Prop :=
  ∃ D > (0 : ℝ), ∀ r : ℝ, 1 ≤ r → ∀ k : ℕ,
    0 ≤ pair d C r k ∧ pair d C r k ≤ D * history α d m r k ∧
    history α d m r (k+1) ≤ D * history α d m r k

/-- Ir4 (3). Both conclusions concern the original rows, with no uniform
positive lower bound on their normalizers. -/
def Moving (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) : Prop :=
  ∀ (u : ℕ → ℝ) (k : ℕ → ℕ), (∀ i, 1 ≤ u i) → Tendsto k atTop atTop →
    (∀ i, 0 < history α d m (u i) (k i)) →
    Tendsto (fun i => (pair d C (u i) (k i + 1) - pair d C (u i) (k i)) /
      history α d m (u i) (k i)) atTop (𝓝 0) ∧
    (Tendsto (fun i => pair d C (u i) (k i) / history α d m (u i) (k i)) atTop (𝓝 0) →
      Tendsto (fun i => wall d m (u i) (k i + 1) /
        history α d m (u i) (k i)) atTop (𝓝 0))

/-- Ir4 (6) with slack. The constants precede the magnification. Its
choice can change the threshold on the inner radius. -/
def Start (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) : Prop :=
  ∃ A > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ᶠ r : ℝ in atTop,
    history α d m r k ≤ A ∧ c ≤ pair d C r k

/-- Inputs from the moving first singlet, the wall estimates, and the
fixed-ratio dipole tests. -/
structure Line (α : ℝ) (d : ℝ → ℝ) (m C : ℝ → ℝ → ℝ) : Prop where
  gap : 0 < α
  spectrum : ∀ s : ℝ, 1 ≤ s → d s ≤ 11/4
  comparison : Comparison α d m C
  moving : Moving α d m C
  start : Start α d m C

variable {α : ℝ} {d : ℝ → ℝ} {m C : ℝ → ℝ → ℝ}

/-- The literal limsup and liminf version of (6) suffices, including
the boundedness needed to interpret real one-sided limits. -/
theorem Start.of_limits {A c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop,
      IsBoundedUnder (· ≤ ·) atTop (fun r => history α d m r k) ∧
      limsup (fun r => history α d m r k) atTop ≤ A ∧
      IsBoundedUnder (· ≥ ·) atTop (fun r => pair d C r k) ∧
      c ≤ liminf (fun r => pair d C r k) atTop) :
    Start α d m C := by
  obtain ⟨B, hB, hAB⟩ := exists_gt (max 0 A) |>.imp fun _ hB => max_lt_iff.mp hB
  refine ⟨B, hB, c/2, half_pos hc, ?_⟩
  filter_upwards [h] with k hk
  obtain ⟨hN, hA, hL, hlow⟩ := hk
  filter_upwards [eventually_lt_of_limsup_lt (hA.trans_lt hAB) hN,
    eventually_lt_of_lt_liminf ((half_lt_self hc).trans_le hlow) hL] with r hr hs
  exact ⟨hr.le, hs.le⟩

theorem Comparison.nonneg (h : Comparison α d m C) {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    0 ≤ history α d m r k := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨hL, hLN, _⟩ := h r hr k
  exact nonneg_of_mul_nonneg_right (hL.trans hLN) hD

theorem Comparison.pair_nonneg (h : Comparison α d m C) {r : ℝ} (hr : 1 ≤ r) (k : ℕ) :
    0 ≤ pair d C r k := by
  obtain ⟨D, _, h⟩ := h
  exact (h r hr k).1

theorem Comparison.pair_eq_zero (h : Comparison α d m C) {r : ℝ} (hr : 1 ≤ r) {k : ℕ}
    (hz : history α d m r k = 0) : pair d C r k = 0 ∧ pair d C r (k+1) = 0 := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨hp, hu, hn⟩ := h r hr k
  rw [hz, mul_zero] at hu hn
  obtain ⟨hp', hu', _⟩ := h r hr (k+1)
  exact ⟨le_antisymm hu hp,
    le_antisymm (hu'.trans (mul_nonpos_of_nonneg_of_nonpos hD.le hn)) hp'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
