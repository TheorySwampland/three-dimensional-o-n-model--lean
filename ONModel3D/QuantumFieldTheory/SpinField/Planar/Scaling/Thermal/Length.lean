module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Upper

/-! The ordinary susceptibility component of reheat/length.
Both exponents are uniform on any fixed mass window. The lower power
is obtained first, so it can be used in the continuum arguments for
rotation invariance and the exclusion of the Newton covariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length

open Critical OrderedPhase.Spectral StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)

variable {D M : ℝ}

/-- Use a common exponent on the two sides. The estimates concern the
actual infinite-volume free state in a single row. -/
theorem growth_of_lower {δ A : ℝ} (hδ : 0 < δ) (hl : Lower D (3/2+δ) A)
    (hr : ∀ P, InWindow D P → RotationalVariance P first)
    (hn : ∀ P, InWindow D P → ¬ Newton P) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ l L : ℕ, 1 ≤ l → l ≤ L → (L : ℝ) * m β ≤ D →
        c * ((L : ℝ) / l)^(3/2+η) * X β l ≤ X β L ∧
        X β L ≤ C * ((L : ℝ) / l)^(2-η) * X β l := by
  obtain ⟨ε,B,hε,hu⟩ := upper hr hn
  let η := min (1/8) (min δ ε)
  have hη : 0 < η := lt_min (by norm_num) (lt_min hδ hε)
  have h₁ : η ≤ 1/8 := min_le_left ..
  have h₂ : η ≤ δ := (min_le_right (1/8) (min δ ε)).trans (min_le_left ..)
  have h₃ : η ≤ ε := (min_le_right (1/8) (min δ ε)).trans (min_le_right ..)
  refine ⟨η,hη,transfer (A := A) (B := B) (by positivity) (by linarith only [h₁]) ?_ ?_⟩
  · intro β hb i j hij hw
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₂)
      (sub_nonneg.mpr (Nat.cast_le.mpr hij))) le_rfl) (hl β hb i j hij hw)
  · intro β hb i j hij hw
    exact (hu β hb i j hij hw).trans (add_le_add_left
      (mul_le_mul_of_nonneg_right (sub_le_sub_left h₃ _)
        (sub_nonneg.mpr (Nat.cast_le.mpr hij))) _)

/-- Conditional assembly on the window m L ≤ D. Each continuum input
may use the full lower history, without assuming a unique critical law. -/
theorem growth (hw : Wire.Input) (h : Meeting D) (hM : 0 ≤ M)
    (hcomp : Comparison D M) (hp : NoPlateau)
    (hr : ∀ δ A : ℝ, 0 < δ → Lower D (3/2+δ) A →
      ∀ P, InWindow D P → RotationalVariance P first)
    (hn : ∀ δ A : ℝ, 0 < δ → Lower D (3/2+δ) A →
      ∀ P, InWindow D P → ¬ Newton P) :
    ∃ η > (0 : ℝ), ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ β ∈ Set.Icc (betaChi / 2) betaChi,
      ∀ l L : ℕ, 1 ≤ l → l ≤ L → (L : ℝ) * m β ≤ D →
        c * ((L : ℝ) / l)^(3/2+η) * susceptibility (XY.freeState β) l ≤
          susceptibility (XY.freeState β) L ∧
        susceptibility (XY.freeState β) L ≤
          C * ((L : ℝ) / l)^(2-η) * susceptibility (XY.freeState β) l := by
  obtain ⟨δ,A,hδ,hl⟩ := lower hw h hM hcomp hp
  exact growth_of_lower hδ hl (hr δ A hδ hl) (hn δ A hδ hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length
