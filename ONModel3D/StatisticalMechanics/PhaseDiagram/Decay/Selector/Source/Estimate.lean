module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Square

/-! A uniform error in a cell times its volume controls its integral.
Summing gives the quadrature error without any disjointness assertion about
the walls of the closed cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open scoped Classical ENNReal Topology


variable {g : ℕ} {x : Cell} {U : Finset Cell} {F : Space → ℝ≥0∞} {δ c : ℝ}

theorem cell_error (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (h : ∀ p ∈ room g x, F p ≠ ∞ ∧ |c - (F p).toReal| ≤ δ) :
    (∫⁻ p in room g x, F p) ≠ ∞ ∧
      |side g ^ 3 * c - (∫⁻ p in room g x, F p).toReal| ≤ side g ^ 3 * δ := by
  have hu : (∫⁻ p in room g x, F p) ≤ ∫⁻ _p in room g x, ENNReal.ofReal (c + δ) := by
    refine setLIntegral_mono' (measurableSet_room _ _) fun p hp => ?_
    rw [← ENNReal.ofReal_toReal (h p hp).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h p hp).2).1])
  have hl : (∫⁻ _p in room g x, ENNReal.ofReal (c - δ)) ≤ ∫⁻ p in room g x, F p := by
    refine setLIntegral_mono' (measurableSet_room _ _) fun p hp => ?_
    rw [← ENNReal.ofReal_toReal (h p hp).1]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (h p hp).2).2])
  rw [setLIntegral_const, volume_room] at hu hl
  have htop := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c + δ))
    (ENNReal.ofReal_ne_top (r := side g ^ 3))
  have hF := ne_top_of_le_ne_top htop hu
  have hs := pow_nonneg (side_pos g).le 3
  have h1 := ENNReal.toReal_mono htop hu
  have h2 := ENNReal.toReal_mono hF hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal (add_nonneg hc hδ)] at h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs] at h2
  have h3 : c - δ ≤ (ENNReal.ofReal (c - δ)).toReal := by
    rcases le_total (c - δ) 0 with h | h
    · exact h.trans ENNReal.toReal_nonneg
    · exact (ENNReal.toReal_ofReal h).symm.le
  exact ⟨hF, abs_le.mpr ⟨by linarith, by linarith [(mul_le_mul_of_nonneg_right h3 hs).trans h2]⟩⟩

theorem region_error (hδ : 0 ≤ δ) {C : Cell → ℝ} (hc : ∀ x, 0 ≤ C x)
    (h : ∀ x ∈ U, ∀ p ∈ room g x, F p ≠ ∞ ∧ |C x - (F p).toReal| ≤ δ) :
    region g U F ≠ ∞ ∧
      |∑ x ∈ U, side g ^ 3 * C x - (region g U F).toReal| ≤ size g U * δ := by
  have h1 (x) (hx : x ∈ U) := cell_error hδ (hc x) (h x hx)
  refine ⟨ENNReal.sum_ne_top.mpr fun x hx => (h1 x hx).1, ?_⟩
  rw [region, ENNReal.toReal_sum fun x hx => (h1 x hx).1, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x hx => (h1 x hx).2).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, size, mul_assoc]

/-- The corner chosen for one node of the quadrature. -/
def sample (g : ℕ) (x : Cell) : Space := WithLp.toLp 2 fun i => side g * x i

theorem sample_mem (g : ℕ) (x : Cell) : sample g x ∈ room g x :=
  fun _ => ⟨le_rfl, le_add_of_nonneg_right (side_pos _).le⟩

/-- The sum approximating the reflected square at one point. -/
def rays (b g : ℕ) (U : Finset Cell) (y : Space) : ℝ :=
  ∑ x ∈ U, side g ^ 3 * potential b (sample g x) y ^ 2

theorem rays_nonneg (b g : ℕ) (U : Finset Cell) (y : Space) : 0 ≤ rays b g U y :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (side_pos _).le _) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source
end
