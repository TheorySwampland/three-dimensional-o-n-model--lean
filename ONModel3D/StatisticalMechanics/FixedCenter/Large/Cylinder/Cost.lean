module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Surface
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The angular curvature of the two ends of a free column with a square
section, center-plane/tilt-cost.md, lines 7–24, equation (1). The bound is
uniform in both fields and in the lengths of both extensions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerBridge.Capacity (indicator)

variable {N : ℕ+} {i j : Fin N}


/-- With `L` the half-width of the section and `n+2` steps between the marked
layers, the curvature per site times the distance is at most the normalized
pressure increase, up to the inverse lengths divided by the squared rotation. -/
theorem tilt_cost (hij : i ≠ j) {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (h0 : 0 < a) (ha : a ≤ 1)
    (k : Fin 3) (L : ℕ) {M : ℕ} [NeZero M] (hM : 2 * L + 1 ∣ M) {g : ℝ} (hg0 : 0 ≤ g)
    (hg : ∀ᶠ n : ℕ in atTop, prismGain β i j (n + 1) M a ≤ g) {p r m n q : ℕ} (hp : p ≤ m)
    (hr : m + (n + 2) ≤ r) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    let h := m + (n + 2 + q)
    let T := t * s * covariance (energy (N := N) (left (k := k) (L := L)) right h β p r m (n + 2) i t s)
      (projection (indicator (layer (Plate k L) h m)) j)
      (projection (indicator (layer (Plate k L) h (m + (n + 2)))) j)
    0 ≤ T ∧ ((n + 2 : ℕ) : ℝ) * T / (2 * L + 1)^2 ≤
      g + 52 * β / a^2 * (1 / ((n + 2 : ℕ) : ℝ) + 1 / (2 * L + 1)) := by
  intro h T
  have h1 : 0 ≤ T := mul_nonneg (mul_nonneg ht hs) ((abs_nonneg _).trans (abs_covariance_le hij hβ))
  refine ⟨h1, ?_⟩
  have h2 := transverse_le (N := N) (quadraticLower hij) hij hβ h0 (Nat.succ_pos (n + 1)) ht hs
    (gain_face hij hβ h0 ha k L hM hg0 hg (q := q) hp hr t s)
  let x : ℝ := ((n + 2 : ℕ) : ℝ)
  let w : ℝ := 2 * L + 1
  have hx : 0 < x := Nat.cast_pos.mpr (Nat.succ_pos (n + 1))
  have hw : 0 < w := by positivity
  have h3 : x * T / w^2 ≤ x * (2 * (26 * β * w^2 + x * (w^2 * (a^2 / 2 * g) +
      β * (2 * w))) / (x * a)^2) / w^2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hx.le) (sq_nonneg _)
  refine h3.trans ?_
  have h4 : x * (2 * (26 * β * w^2 + x * (w^2 * (a^2 / 2 * g) + β * (2 * w))) / (x * a)^2) / w^2 =
      g + 52 * β / a^2 * (1 / x) + 4 * β / a^2 * (1 / w) := by
    field_simp
    ring
  rw [h4, mul_add, ← add_assoc]
  refine add_le_add_right (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
    (sq_nonneg _)) (by positivity)) _
  linarith only [hβ]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
