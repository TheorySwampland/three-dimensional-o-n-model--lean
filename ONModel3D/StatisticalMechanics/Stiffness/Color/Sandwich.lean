module

public import ONModel3D.StatisticalMechanics.Stiffness.Color.Kernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The marked kernel lies between the truncated and the full two-point function
of the signs, both multiplied by the amplitudes. The paths which end at two
fields weigh at most the product of the two conditional means,
continuity/scalar-variance/potential.md, section 1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory Function
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open FixedCenter.Large.Wick (path path_nonneg)
open Mark (mass mass_pos signMean signSum pin fieldSource)
open scoped Topology

variable {β s s' : ℝ} {Λ Ω : Finset Site} {a ξ : Site → ℝ} {x y : Site}

/-- The marked kernel is at most the two-point function, continuity/road.md (3). -/
theorem kernel_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    kernel β s a x y ≤ a x * a y * correlation β s a x y := by
  refine le_of_tendsto_of_tendsto (tendsto_boxKernel hβ hs ha x y)
    ((tendsto_plusBox hβ ha s (continuous_pair x y)).const_mul _) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  exact boxKernel_le_pair hβ hs ha (hΛ (by simp)) (hΛ (by simp))

/-- The paths which end at two fields weigh at most the product of the means. -/
theorem pair_sub_kernel_le {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {ℓ a : V → ℝ}
    (hs : ∀ x y, J x y = J y x) (hJ : ∀ x y, 0 ≤ J x y) (hℓ : ∀ i, 0 ≤ ℓ i) (ha : ∀ i, 0 ≤ a i)
    (i j : V) : a i * a j * signMean J ℓ (word (Pi.single i 1 + Pi.single j 1)) a -
      Mark.kernel J ℓ a i j ≤
        a i * signMean J ℓ (word (Pi.single i 1)) a * (a j * signMean J ℓ (word (Pi.single j 1)) a) := by
  have hz (r : V → ℝ) := mass_pos (J := J) (ℓ := ℓ) r
  have hc := fun i => Mark.continuous_fieldSource (J := J) (ℓ := ℓ) (d := ℓ) i
  let M (r : V → ℝ) (j : V) := signMean J ℓ (word (Pi.single j 1)) r
  have hw (j : V) : (fun u : V → ℤˣ => ((u j : ℤ) : ℝ)) = word (Pi.single j 1) :=
    funext fun u => (word_single j u).symm
  have hp (r : V → ℝ) (j : V) : path J (fieldSource J ℓ ℓ) j r = r j * M r j * mass J ℓ r := by
    rw [Mark.path_eq_marked, Mark.marked_own hs, hw]
    simp only [M, signMean]
    rw [mul_assoc, div_mul_cancel₀ _ (hz r).ne']
  have hM0 (r : V → ℝ) (hr : ∀ i, 0 ≤ r i) (j : V) : 0 ≤ M r j := word_nonneg hJ hℓ hr _
  have h := path_le_mul (J := J) (J' := J) (g := fieldSource J ℓ ℓ)
    (g' := fun x r => ℓ x * path J (fieldSource J ℓ ℓ) j r) (ρ := fun r => r j * M r j) hJ
    (fun _ _ => le_rfl) hc (fun x => continuous_const.mul
      (FixedCenter.Large.Wick.continuous_path hc j))
    (fun i r => mul_nonneg (hℓ i) (hz r).le) (fun r hr => mul_nonneg (hr j) (hM0 r hr j))
    (fun r hr i t ht => by
      have hle (k : V) : update r i t k ≤ r k := by
        by_cases hk : k = i
        · subst hk
          simpa using ht.2
        · simp [hk]
      refine mul_le_mul (hle j) ((le_abs_self _).trans (abs_word_le
        (fun i j => (abs_of_nonneg (hJ i j)).le) (fun i => (abs_of_nonneg (hℓ i)).le)
          (fun k => ?_) _)) (hM0 _ (update_nonneg' hr ht.1) j) (hr j)
      rw [abs_of_nonneg (update_nonneg' hr ht.1 k)]
      exact hle k)
    (fun x r _ => by rw [hp, fieldSource]; exact (by ring : _ = _).le) i ha
  have h1 := Mark.pair_eq_path (ℓ := ℓ) hs i j a
  have h2 : (fun s : V → ℤˣ => ((s i : ℤ) : ℝ) * ((s j : ℤ) : ℝ)) =
      word (Pi.single i 1 + Pi.single j 1) :=
    funext fun u => by rw [word_add, word_single, word_single]
  rw [hp] at h
  rw [h2] at h1
  rw [Mark.kernel_eq_path, signMean, ← mul_div_assoc, h1, ← sub_div, add_sub_cancel_left,
    div_le_iff₀ (hz a)]
  refine h.trans_eq ?_
  simp only [M]
  ring

/-- The difference of the two-point function and the kernel. -/
theorem mul_correlation_sub_kernel_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    a x * a y * correlation β s a x y - kernel β s a x y ≤ height β s a x * height β s a y := by
  refine le_of_tendsto_of_tendsto (((tendsto_plusBox hβ ha s (continuous_pair x y)).const_mul _).sub
    (tendsto_boxKernel hβ hs ha x y))
      (((tendsto_plusBox hβ ha s (Frozen.continuous_sign x)).const_mul _).mul
        ((tendsto_plusBox hβ ha s (Frozen.continuous_sign y)).const_mul _)) ?_
  filter_upwards [eventually_ge_atTop {x, y}] with Λ hΛ
  have hx : x ∈ Λ := hΛ (by simp)
  have hy : y ∈ Λ := hΛ (by simp)
  simp only [plusBox_pair hx hy, plusBox_sign hx, plusBox_sign hy, boxKernel_in β s a hx hy]
  exact pair_sub_kernel_le (inner_symm β Λ) (inner_nonneg hβ) (outer_nonneg hβ hs ha)
    (a := within Λ a) (fun i => ha i) ⟨x, hx⟩ ⟨y, hy⟩

/-- The kernel is at least the truncated two-point function. -/
theorem mul_covariance_le_kernel (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    a x * a y * covariance β s a x y ≤ kernel β s a x y := by
  have h := mul_correlation_sub_kernel_le hβ hs ha x y
  rw [covariance, mul_sub]
  rw [height, height] at h
  linarith only [h]

/-- The kernel exceeds the truncated two-point function by at most the product
of the conditional means. -/
theorem kernel_sub_mul_covariance_le (hβ : 0 ≤ β) (hs : 0 ≤ s) (ha : ∀ x, 0 ≤ a x) (x y : Site) :
    kernel β s a x y - a x * a y * covariance β s a x y ≤ height β s a x * height β s a y := by
  have h := kernel_le hβ hs ha x y
  rw [covariance, mul_sub, height, height]
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
