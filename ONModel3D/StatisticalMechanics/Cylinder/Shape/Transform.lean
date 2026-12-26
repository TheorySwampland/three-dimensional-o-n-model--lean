module

public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Label
public import ONModel3D.StatisticalMechanics.Cylinder.Shape.Width
import Mathlib.Tactic

/-! Conjugation, absence of aliasing for fixed labels, and the normalization of the nonconstant readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open MeasureTheory Filter
open scoped Topology ComplexConjugate

variable {N L : ℕ+} {β ρ m δ t : ℝ} {r : ℕ} {k : Frequency}
variable [NeZero r]

theorem fourier_eq (k : Frequency) (f : Box L r → ℝ) :
    fourier L r k f = ∑ x, (f x : ℂ) * phase L r k x := rfl

theorem fourier_neg (k : Frequency) (f : Box L r → ℝ) :
    fourier L r (-k) f = conj (fourier L r k f) := by
  simp only [fourier_eq, phase_neg, map_sum, map_mul, Complex.conj_ofReal]

theorem reading_neg (k : Frequency) (i : Fin N) (σ : Box L r → Spin N) :
    reading L r (-k) i σ = conj (reading L r k i σ) := by
  rw [reading, reading, fourier_neg, map_div₀, Complex.conj_ofReal]

theorem residue_eq_zero (hk : fundamental L r k) : residue L r k = 0 ↔ k = 0 := by
  refine ⟨fun h => ?_,fun h => h ▸ residue_zero L r⟩
  rw [← represent_residue hk, h, ← residue_zero L r, represent_residue (fundamental_zero L r)]

theorem phase_sum (hk : fundamental L r k) (hne : k ≠ 0) :
    ∑ x, phase L r k x = 0 := by
  simp only [phase, FixedCenter.Large.Spectrum.character_comm (residue L r k),
    FixedCenter.Large.Spectrum.sum_character, ite_eq_right (mt (residue_eq_zero hk).mp hne)]

theorem fourier_sub_const (hk : fundamental L r k) (hne : k ≠ 0)
    (f : Box L r → ℝ) (c : ℝ) :
    fourier L r k (fun x => f x - c) = fourier L r k f := by
  simp only [fourier_eq, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum, phase_sum hk hne, mul_zero, sub_zero]

theorem eventually_fundamental (r : ℕ) [NeZero r] (k : Frequency) :
    ∀ᶠ L in widths, fundamental L r k := by
  have h (x : ℤ) : ∀ᶠ L in widths, -(L.val:ℤ) ≤ 2*x ∧ 2*x < L.val := by
    filter_upwards [(tendsto_PNat_val_atTop_atTop.mono_left widths_le).eventually_gt_atTop
      (2*x).natAbs] with L hL
    omega
  filter_upwards [h k.1, eventually_all.mpr fun i => h (k.2 i)] with L hj hn
  have hv := Nat.le_mul_of_pos_left L.val (NeZero.pos r)
  refine ⟨by omega,?_⟩
  rintro _ he i
  cases he
  exact hn i

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
