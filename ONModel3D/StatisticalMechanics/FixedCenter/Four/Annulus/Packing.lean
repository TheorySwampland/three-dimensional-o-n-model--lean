module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus.Definition
import Mathlib.Tactic

/-! Pack the comparison window with closed intervals of length y and
spacing 2y. A strict gap avoids any assumption on atoms of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus

open MeasureTheory Finset
open scoped Function

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {r F G : X → ℝ} {h A y : ℝ}

def count (h y : ℝ) := ⌊h^2 / (2*y)⌋₊ + 1

def offset (h y : ℝ) (i : ℕ) := 65536*h^2 + (i:ℝ) * (2*y)

def band (r : X → ℝ) (h y : ℝ) (i : ℕ) :=
  {x | offset h y i ≤ r x ^ 2 ∧ r x ^ 2 ≤ offset h y i + y}

theorem count_bound (h : ℝ) (hy : 0 < y) :
    h^2 ≤ (count h y : ℝ) * (2*y) := by
  rw [← div_le_iff₀ (by positivity), count, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

theorem offset_mem (hy : 0 < y) {i : ℕ} (hi : i ∈ range (count h y)) :
    65536*h^2 ≤ offset h y i ∧ offset h y i ≤ 65537*h^2 := by
  have h₁ : i ≤ ⌊h^2 / (2*y)⌋₊ := Nat.le_of_lt_succ (mem_range.mp hi)
  have h₂ := (Nat.cast_le.mpr h₁).trans (Nat.floor_le (by positivity : 0 ≤ h^2 / (2*y)))
  unfold offset
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [(le_div_iff₀ (by positivity)).mp h₂]⟩

theorem offset_lt (h : ℝ) (hy : 0 < y) {i j : ℕ} (hij : i < j) :
    offset h y i + y < offset h y j := by
  have hi : (i:ℝ)+1 ≤ j := by exact_mod_cast hij
  unfold offset
  linarith only [hy,mul_le_mul_of_nonneg_right hi hy.le]

theorem band_measurable (hr : Measurable r) (h y : ℝ) (i : ℕ) :
    MeasurableSet (band r h y i) :=
  (measurableSet_le measurable_const (hr.pow_const 2)).inter
    (measurableSet_le (hr.pow_const 2) measurable_const)

omit [MeasurableSpace X] in
theorem band_disjoint (r : X → ℝ) (h : ℝ) (hy : 0 < y) :
    Pairwise (Disjoint on band r h y) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun _ hi hj => ?_
  rcases hij.lt_or_gt with hlt | hlt
  · exact (offset_lt h hy hlt).not_ge (hj.1.trans hi.2)
  exact (offset_lt h hy hlt).not_ge (hi.1.trans hj.2)

theorem sum_band_le (hr : Measurable r) (hG : Integrable G μ)
    (hg : ∀ᵐ x ∂μ, 0 ≤ G x) (h : ℝ) (hy : 0 < y) :
    (∑ i ∈ range (count h y), ∫ x in band r h y i, G x ∂μ) ≤ ∫ x, G x ∂μ := by
  rw [← integral_biUnion_finset _ (fun i _ => band_measurable hr h y i)
    (fun _ _ _ _ hij => band_disjoint r h hy hij) (fun _ _ => hG.integrableOn)]
  exact setIntegral_le_integral hG hg

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Annulus
end
