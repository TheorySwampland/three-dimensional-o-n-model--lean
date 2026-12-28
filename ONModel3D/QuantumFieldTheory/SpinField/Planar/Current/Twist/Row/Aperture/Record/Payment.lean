module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Obstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.Interval

/-! Dense intervals with little increase would give one embedded
sequence of marked rows. For every fixed offset, all the associated
comparisons hold eventually on those rows, contradicting the
reflected-square obstruction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record

open Filter NonGaussian StatisticalMechanics.PhaseDiagram
open IntegerCharge.Growth.History (count Pays saved peak_mono)
open Scaling.Thermal.Length (X)
open Scaling.Thermal.Length.Marked (Wide WidePairs)
open Scaling.Thermal.Length.Marked.Series (segment middle_bounds)
open Scaling.Thermal.Length.Return (middle_shift)
open Region.Sparse (critical row index marks bad)

variable {α H ρ ε : ℝ}

private theorem intervals {V : ℕ → ℝ} {E : Set ℕ} (hm : Monotone V)
    (h : ¬ Pays E V) :
    ∃ γ > (0:ℝ), ∃ z : ℕ → ℕ, ∀ r : ℕ,
      γ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z r + 2*8^r) (z r + 4*8^r) ∧
      ∀ i j : ℕ, z r + 2*8^r ≤ i → j < z r + 4*8^r → V j ≤ V i + 1 := by
  unfold Pays at h
  push Not at h
  obtain ⟨γ,hγ,h⟩ := h
  refine ⟨γ,hγ,?_⟩
  have pick (r : ℕ) : ∃ z : ℕ,
      γ/2 * (↑(2*8^r:ℕ):ℝ) ≤ count E (z + 2*8^r) (z + 4*8^r) ∧
      ∀ i j : ℕ, z + 2*8^r ≤ i → j < z + 4*8^r → V j ≤ V i + 1 := by
    obtain ⟨L,hL⟩ := segment E hγ (2*8^r)
    obtain ⟨a,b,hab,he,hv⟩ := h (L+1) (by omega)
    obtain ⟨n, hn, hn', ht⟩ := hL a b (by omega) (by
      rw [Nat.cast_sub (by omega : a ≤ b)]
      exact he)
    refine ⟨n-2*8^r, ?_, ?_⟩
    · rw [show n - 2*8^r + 4*8^r = n + 2*8^r by omega, Nat.sub_add_cancel (by omega)]
      exact ht
    intro i j hi hj
    exact ((hm (show j ≤ b by omega)).trans hv.le).trans
      (add_le_add (hm (show a ≤ i by omega)) le_rfl)
  choose z hz₁ hz₂ using pick
  exact ⟨z, fun r => ⟨hz₁ r, hz₂ r⟩⟩

theorem pays (hα : 0 < α) (hα' : α < 1/8) (hH : 1 ≤ H)
    (hu : ∀ j : ℕ, Charge.Regular (X betaChi) (1+α) H (2^j))
    (hρ : 3-α < ρ) (hr : ρ < 3) (hε : 0 < ε) :
    Pays {j | ε ≤ Charge.gap (XY.freeState betaChi) (2^j)}
      (saved (XY.freeState betaChi) ρ) := by
  have he : {j | ε ≤ Charge.gap (XY.freeState betaChi) (2^j)} = bad α H ε := by
    ext j
    exact ⟨fun h => ⟨hu j, h⟩, fun h => h.2⟩
  rw [he]
  by_contra h
  obtain ⟨γ, hγ, z, hz⟩ := intervals (peak_mono _) h
  obtain ⟨C,hC,hw⟩ := wide hα hα' hH hu hρ hr
  refine Region.Sparse.obstruct (z := z) hα (zero_lt_one.trans_le hH) hε
    (by linarith only [hρ,hα'] : 3/2 < ρ) hr hC hγ (fun r => (hz r).1) ?_
  intro d hd
  filter_upwards [middle_shift d, eventually_ge_atTop d] with k ht hkd hj hi
  let r := Nat.log 8 k
  let j := index z k
  let i := index z (k-d)
  have hij : i + d = j := by
    simp only [i,j,index,(ht hj.1).2]
    omega
  have hl := (middle_bounds hi.1).1
  rw [(ht hj.1).2] at hl
  have hu' : k < 4*8^r := (middle_bounds hj.1).2
  have hi' : z r + 2*8^r ≤ i := by
    unfold i index
    rw [(ht hj.1).2]
    exact Nat.add_le_add_left hl _
  have hj' : j < z r + 4*8^r := by
    change z r + k < z r + 4*8^r
    omega
  change Wide α ρ C critical (j+2-2-d) (j+2-2)
  rw [Nat.add_sub_cancel, show j-d=i by omega]
  exact hw i j (by omega) ((hz r).2 i j hi' hj')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Record
