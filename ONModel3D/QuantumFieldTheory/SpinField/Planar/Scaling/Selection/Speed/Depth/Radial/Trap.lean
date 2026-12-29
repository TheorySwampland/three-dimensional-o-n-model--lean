module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Exponential.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Late lower bounds on both sides of a witness confine its displacement
from the observation time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Filter Real

theorem trap_error {b : ℝ → ℝ} {t₀ η B β C c : ℝ} (hη : 0 < η)
    (hb : ∀ s ≥ t₀, 0 ≤ b s) (hB : ∀ s ≥ t₀, b s ≤ B)
    (hC : 0 < C) (hc : 0 < c) (hβ : 0 < β) (hβ' : β < 1) :
    let H := exponential b t₀ η
    ∃ R > (0 : ℝ), ∃ L : ℝ, ∀ s ≥ L, ∀ t ≥ L,
      0 < b s → error β t ≤ H t → H t ≤ 2 * exp (-η * |s - t|) * b s →
      c * b s ≤ C * (H (s + R) + error β (s + R)) →
      c * b s ≤ C * (H (s - R) + error β (s - R)) → |s - t| ≤ R := by
  dsimp only
  let R := (4 * C / c + 1) / η
  have hR : 0 < R := by dsimp [R]; positivity
  have hRmul : η * R = 4 * C / c + 1 := by
    change η * ((4 * C / c + 1) / η) = _
    rw [mul_comm η, div_mul_cancel₀ _ hη.ne']
  have hdecay : 4 * C * exp (-η * R) < c := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    calc
      4 * C = c * (4 * C / c) := by rw [mul_comm c, div_mul_cancel₀ _ hc.ne']
      _ < c * (η * R + 1) := by
        apply mul_lt_mul_of_pos_left _ hc
        rw [hRmul]
        linarith
      _ ≤ c * exp (η * R) := mul_le_mul_of_nonneg_left (add_one_le_exp _) hc.le
  obtain ⟨T, hslow⟩ := (Equator.Peak.eventually_slow hβ hβ' hη).exists
  refine ⟨R, hR, T + R, ?_⟩
  intro s hs t ht hbs he hp hright hleft
  have ht' : T ≤ t := by linarith only [ht, hR]
  have reject (u : ℝ) (hu : T ≤ u) (hd : |u - t| = |s - t| - R)
      (hlow : c * b s ≤ C * (exponential b t₀ η u + error β u)) : False := by
    have herr := (hslow u hu t ht').trans he
    rw [Equator.Peak.weight, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at herr
    have hsum : exponential b t₀ η u + error β u ≤ 4 * exp (-η * R) * b s := by
      calc
        _ ≤ exp (η * |u - t|) * (exponential b t₀ η t + exponential b t₀ η t) := by
          rw [mul_add]
          exact add_le_add (exponential_le_mul hη.le hb hB u t) herr
        _ ≤ exp (η * |u - t|) * (2 * exp (-η * |s - t|) * b s +
            2 * exp (-η * |s - t|) * b s) :=
          mul_le_mul_of_nonneg_left (add_le_add hp hp) (exp_pos _).le
        _ = 4 * (exp (η * |u - t|) * exp (-η * |s - t|)) * b s := by ring
        _ = _ := by
          rw [hd, ← exp_add, show η * (|s - t| - R) + -η * |s - t| = -η * R by ring]
    apply (not_lt_of_ge hlow)
    refine (mul_le_mul_of_nonneg_left hsum hC.le).trans_lt ?_
    rw [show C * (4 * exp (-η * R) * b s) = (4 * C * exp (-η * R)) * b s by ring]
    exact mul_lt_mul_of_pos_right hdecay hbs
  by_contra hfar
  have hfar' := lt_of_not_ge hfar
  rcases le_total t s with hts | hst
  · have hd : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr hts)
    have hu : t ≤ s - R := by linarith only [hd, hfar']
    apply reject (s - R) (by linarith only [hs]) _ hleft
    rw [hd, abs_of_nonneg (sub_nonneg.mpr hu)]
    ring
  · have hd : |s - t| = -(s - t) := abs_of_nonpos (sub_nonpos.mpr hst)
    have hu : s + R ≤ t := by linarith only [hd, hfar']
    apply reject (s + R) (by linarith only [hs, hR]) _ hright
    rw [hd, abs_of_nonpos (sub_nonpos.mpr hu)]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
