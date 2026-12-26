module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Center
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Transfer
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Band.Result

/-! Applying the two-copy estimate to the quadratic difference, then removing
the change of field scale in the doubled-label comparison. This proves the
fourth-harmonic bound of centerstep/band.md in both signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic

open Filter MeasureTheory PhaseDiagram
open LeeYang (mean)

variable {N : ℕ+} {β : ℝ} {a b i j : Fin N}

/-- The power of the quartic field. -/
def power : ℝ := 4 * r / (2 + r)

theorem one_le_power : 1 ≤ power := by norm_num [power, r]

theorem fourth_unit (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hij : i ≠ j) {ε : ℝ} (hε : |ε| = 1) :
    Upper β power (fun s => ε * fourth i j s) := by
  obtain ⟨C, hC, hc⟩ := Band.replica hβ (continuous_second i j)
    (dominated_second hβ i j) (second_signed hN hp hab hij)
  have h : Upper β power (fun s => ε / 512 * fourth i j s) := by
    refine Upper.of_small one_le_power ((continuous_fourth i j).const_mul _)
      ⟨C, hC, fun s hs hs1 => ?_⟩
    filter_upwards [hc s hs hs1] with k hk
    have he : 512 * |s * (ε / 512)| = s := by
      rw [abs_mul, abs_of_pos hs, abs_div, hε, abs_of_pos (by norm_num : (0 : ℝ) < 512)]
      ring
    have hq := exp_fourth_torus hβ.le (dyadicProjection k) hij (s * (ε / 512))
    rw [he] at hq
    have hm := (Real.log_le_iff_le_exp
      (pair_pos β (dyadicProjection k) (continuous_second i j) s)).mp hk
    simpa only [moment, power, ← Finset.mul_sum, mul_assoc] using hq.trans hm
  exact (h.scale (by norm_num : (0 : ℝ) < 512)).congr fun _ => by ring

theorem fourth_upper (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hij : i ≠ j) : Upper β power (fourth i j) :=
  (fourth_unit hN hβ hp hab hij abs_one).congr fun _ => one_mul _

theorem fourth_negative (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hij : i ≠ j) : Upper β power (fun s => -fourth i j s) :=
  (fourth_unit hN hβ hp hab hij (ε := -1) (by simp)).congr fun _ => neg_one_mul _

/-- Rotation of the whole graph leaves the exponential moment unchanged,
so the volume threshold and constant are uniform in the rotation. -/
theorem Upper.uniform {F : Spin N → ℝ} {q : ℝ}
    (h : Upper β q F) (h' : Upper β q (fun s => -F s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        Real.log (moment β (fun t => F (rotateSpin U t)) s k) ≤
          C * |s| ^ q * Fintype.card (DyadicTorus k) := by
  obtain ⟨C, hC, hc⟩ := h.signed h'
  refine ⟨C, hC, fun s hs => ?_⟩
  filter_upwards [hc s hs] with k hk U
  rw [moment, ← Large.Charge.mean_rotated β (dyadicProjection k) U] at hk
  exact hk

/-- The real part of the fourth power in any rotated coordinate plane. -/
theorem fourth_pressure (hN : 4 ≤ N.val) (hβ : 0 < β) (hp : Five.PressureBound β a b)
    (hab : a ≠ b) (hij : i ≠ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, |s| ≤ 1 → ∀ᶠ k in atTop,
      ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N,
        Real.log (mean (Large.action β (dyadicProjection k)) (fun σ : DyadicTorus k → Spin N =>
          Real.exp (s * ∑ x, fourth i j (rotateSpin U (σ x))))) ≤
            C * |s| ^ (4 * r / (2 + r)) * Fintype.card (DyadicTorus k) :=
  (fourth_upper hN hβ hp hab hij).uniform (fourth_negative hN hβ hp hab hij)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic
end
