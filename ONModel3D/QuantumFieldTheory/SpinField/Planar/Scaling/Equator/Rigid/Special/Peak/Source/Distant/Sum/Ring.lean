module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Sum.Count
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A counting bound of dimension three suffices for the tail of
any summable kernel, even after restricting to a finite set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant

open Real Set Metric Critical NonGaussian Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame dyadicCost dyadicCost_ge dyadic)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {F : Frame} {D : Finset Site} {x : Point 2} {R δ K C T u v : ℝ}
    {y : Site → ℝ} {f : Site → ℝ}

def outerSet (D : Finset Site) (y : Site → ℝ) (u : ℝ) :=
  D.filter fun z => u⁻¹ ≤ y z

theorem ring_sum (hc : Enclosed F y C) (_hC : 0 ≤ C) (hK : 0 ≤ K) (hd : 0 < δ)
    (hf : ∀ z ∈ D, |f z| ≤ K * bulk F * y z ^(-3-δ))
    (hu : 0 < u) (hv : u ≤ v) (h₁ : v ≤ 1) (h₂ : v ≤ 2*u) :
    |(∑ z ∈ outerSet D y u, f z) - ∑ z ∈ outerSet D y v, f z| ≤
      K*C*8*v^δ := by
  let I := outerSet D y v \ outerSet D y u
  have h₀ := hu.trans_le hv
  have hj : v⁻¹ ≤ u⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le hu hv
  have hk : 1 ≤ v⁻¹ := (one_le_inv₀ h₀).mpr h₁
  have hs : outerSet D y u ⊆ outerSet D y v := by
    intro z hz
    obtain ⟨hz,h⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz,hj.trans h⟩
  have hb : ∀ z ∈ I, y z ≤ 2*v⁻¹ := by
    intro z hz
    obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hz
    have hh : y z < u⁻¹ := lt_of_not_ge fun he =>
      hn (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,he⟩)
    exact hh.le.trans (by field_simp; linarith only [h₂])
  have hi := hc (by linarith only [hk] : 1 ≤ 2*v⁻¹) hb
  rw [abs_sub_comm,← Finset.sum_sdiff_eq_sub hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he : ∀ z ∈ I, |f z| ≤ K * bulk F * (v⁻¹)^(-3-δ) := by
    intro z hz
    obtain ⟨hz,hh⟩ := Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1
    exact (hf z hz).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (inv_pos.mpr h₀) hh (by linarith only [hd]))
      (mul_nonneg hK (bulk_pos F).le))
  refine (Finset.sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul]
  have hP := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi hK)
    (rpow_nonneg (inv_pos.mpr h₀).le (-3-δ))
  refine le_trans (le_of_eq (by ring)) (hP.trans_eq ?_)
  rw [← rpow_neg_eq_inv_rpow,show -(-3-δ) = ((3:ℕ):ℝ)+δ by push_cast; ring,
    rpow_add h₀,rpow_natCast]
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Distant
end
