module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.TilingError
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Empirical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the two tiled charges using the common translation average
of one fixed tile, os/vector/surface.md, lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory LayerChain

variable {N : ℕ+} {β : ℝ}

private theorem compare_scaled {u v z w b d A ε : ℝ}
    (hb : 0 < b) (hd : 0 < d) (hA : d ≤ A) (he : 0 < ε)
    (hu : |u - z / b| ≤ ε/3 * A) (hv : |v - d*w / b| ≤ ε/3 * A)
    (hz : |z / d - w| ≤ ε/3 * b) : u ≤ v + ε * A := by
  have h : z / b - d*w / b ≤ ε/3 * A := by
    rw [← sub_div, div_le_iff₀ hb]
    have h₁ := (div_le_iff₀ hd).mp (sub_le_iff_le_add.mp (abs_le.mp hz).2)
    calc
      z - d*w ≤ (ε/3 * b + w) * d - d*w := sub_le_sub h₁ le_rfl
      _ = ε/3 * d * b := by ring
      _ ≤ ε/3 * A * b := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA (by positivity)) hb.le
  linarith only [(abs_le.mp hu).2, (abs_le.mp hv).1, h]

theorem compare_charge (k : Fin 3) (hβ : 0 ≤ β) (r : ℕ)
    (ρ : ProbabilityMeasure (SpinConfiguration N)) (ht : IsTranslationInvariant ρ)
    (hu : ∀ (b : ℕ) {δ : ℝ}, 0 < δ → ∀ᶠ L in atTop, ∀ μ ν : State N β,
      |(∑ x ∈ face k L, charge k (face k b) hβ r 0 (translate x μ.val) (translate x ν.val)) /
        ((face k L).card : ℝ) - charge k (face k b) hβ r 0 ρ ρ| ≤ δ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, ∀ μ ν : State N β,
      charge k (face k L) hβ r 0 μ.val ν.val ≤
        charge k (face k L) hβ r 0 ρ ρ + ε * ((face k L).card : ℝ) := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨b, hb⟩ := eventually_tiling (N := N) k hβ r he'
  have hu' := (tendsto_inner b).eventually (hu b (mul_pos he' (area_pos k b)))
  filter_upwards [hb, hu', eventually_ge_atTop (2*b)] with L hL hU hl μ ν
  have hs : ((face k (radius b (index b L))).card : ℝ) ≤ (face k L).card := by
    have := (index_bounds b L hl).1
    exact Nat.cast_le.mpr (Finset.card_le_card (face_mono k (by omega)))
  have hr := hL 0 ρ ρ
  simp only [(translationInvariant_iff _).mp ht, Finset.sum_const, nsmul_eq_mul] at hr
  exact compare_scaled (area_pos k b) (area_pos k _) hs he (hL 0 μ.val ν.val) hr (hU μ ν)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
