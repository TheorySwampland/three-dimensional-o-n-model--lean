module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Shoulder.Rate.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common cutoff for the shoulder opening and the vertical sweep.
At that cutoff the two wall costs and the bottom cost are controlled
by a single power, both for affine shoulders and for curved ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Rate

open Real

private theorem fourth {q : ℝ} (hq : 0 < q) : (q^(1/4:ℝ))^4 = q := by
  rw [← rpow_mul_natCast hq.le]
  norm_num

theorem threshold {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ ∀ q : ℝ, 0 < q → q ≤ p →
      q^(1/4:ℝ) ≤ δ ∧ 4*q ≤ q^(1/4:ℝ)/200 ∧ q ≤ δ := by
  let a := min δ (1/800)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a^4,by positivity,fun q hq hq' => ?_⟩
  let ε := q^(1/4:ℝ)
  have he : 0 < ε := rpow_pos_of_pos hq _
  have h₄ : ε^4 = q := fourth hq
  have hε : ε ≤ a := le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) ha.le (h₄.trans_le hq')
  have hd := hε.trans (min_le_left δ (1/800))
  have h₃ : ε^3 ≤ 1/800 := (pow_le_of_le_one he.le (hd.trans hu) (by decide : (3:ℕ) ≠ 0)).trans
    (hε.trans (min_le_right δ _))
  refine ⟨hd,?_,h₄.ge.trans ?_⟩
  · change 4*q ≤ ε/200
    linarith only [h₄,mul_le_mul_of_nonneg_left h₃ he.le]
  exact (pow_le_of_le_one he.le (hd.trans hu) (by decide : (4:ℕ) ≠ 0)).trans hd

theorem cost {ν q : ℝ} (_hν : 0 < ν) (hv : ν ≤ 1) (hq : 0 < q) (hu : q ≤ 1) :
    let ε := q^(1/4:ℝ)
    q + q/(ε/200*ε^2) + ε^ν ≤ 202*q^(ν/4) := by
  intro ε
  have he : 0 < ε := rpow_pos_of_pos hq _
  have heq : q/(ε/200*ε^2) = 200*ε := by
    apply (div_eq_iff (by positivity : ε/200*ε^2 ≠ 0)).mpr
    exact (fourth hq).symm.trans (by change ε^4 = _; ring)
  have hp : q ≤ q^(ν/4) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge hq hu (show ν/4 ≤ 1 by linarith only [hv])
  have hε : ε ≤ q^(ν/4) :=
    rpow_le_rpow_of_exponent_ge hq hu (show ν/4 ≤ 1/4 by linarith)
  have hm : ε^ν = q^(ν/4) := by
    unfold ε
    rw [← rpow_mul hq.le,show (1/4:ℝ)*ν = ν/4 by ring]
  linarith only [heq,hp,hε,hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Shoulder.Rate
end
