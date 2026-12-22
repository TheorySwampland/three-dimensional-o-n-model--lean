module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A positive linear functional on time readings gives the
interpolation in `xy-threshold/dormant/residence.md` (9).
The first, second and third moments all use the same weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open XY (evaluation freeState)
open Bridge Bridge.Arm Dipole
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold
  (free_at_chi betaChi_pos)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {P : Site → ℝ}

variable {Ω : Type*} {W : (Ω → ℝ) →ₗ[ℝ] ℝ} {w : Site → Ω → ℝ} {Z : Ω → ℝ}
  {μ : ProbabilityMeasure (SpinConfiguration 2)} {b : Site}
  {E F S : Finset Site} {M N a c t : ℝ}

/-- The exact first moment may be replaced by an upper bound. For
the second moment the spare factor two permits rounding bounded
readings down on a finite grid. -/
structure Time (μ : ProbabilityMeasure (SpinConfiguration 2)) (b : Site)
    (E F S : Finset Site) (W : (Ω → ℝ) →ₗ[ℝ] ℝ) (w : Site → Ω → ℝ) : Prop where
  mono : Monotone W
  nonneg : ∀ x ∈ S, 0 ≤ w x
  one : ∀ x ∈ S, W (w x) ≤ first μ b x
  two : ∀ x ∈ E, ∀ y ∈ F, second μ b x y / 2 ≤ W (w x * w y)

/-- Square interpolation with an upper bound on the cubic moment.
Use the nonnegative polynomial `Z (M - W(Z²) Z)²`. -/
theorem square_le (hw : Monotone W) (hz : 0 ≤ Z) (hm : 0 < M) (h : W (Z^3) ≤ M) :
    W (Z^2)^2 ≤ M * W Z := by
  let B := W (Z^2)
  have hp : (2 * M * B) • (Z^2) ≤ M^2 • Z + B^2 • (Z^3) := by
    intro s
    simp only [Pi.smul_apply, smul_eq_mul, Pi.pow_apply, Pi.add_apply]
    linarith only [mul_nonneg (show 0 ≤ Z s from hz s) (sq_nonneg (M - B * Z s))]
  have hf := hw hp
  rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hf
  apply le_of_mul_le_mul_left _ hm
  unfold B at hf
  linarith only [hf, mul_le_mul_of_nonneg_left h (sq_nonneg (W (Z^2)))]

theorem Time.first_sum (h : Time μ b E F S W w)
    (hv : ∀ x ∈ S, first μ b x < a) :
    W (∑ x ∈ S, w x) ≤ (S.card : ℝ) * a := by
  rw [map_sum]
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
    (s := S) (g := fun _ => a) (fun x hx => (h.one x hx).trans (hv x hx).le)

theorem Time.second_sum (h : Time μ b E F S W w)
    (hE : E ⊆ S) (hF : F ⊆ S)
    (hk : ∀ x ∈ E, ∀ y ∈ F, c ≤ second μ b x y / 2) :
    E.card * (F.card * c) ≤ W ((∑ x ∈ S, w x)^2) := by
  have h₁ := Finset.sum_le_sum (s := E) fun x hx => Finset.sum_le_sum (s := F)
    fun y hy => (hk x hx y hy).trans (h.two x hx y hy)
  simp only [Finset.sum_const, nsmul_eq_mul, ← map_sum, ← Finset.mul_sum,
    ← Finset.sum_mul] at h₁
  refine h₁.trans (h.mono ?_)
  rw [sq]
  exact mul_le_mul
    (Finset.sum_le_sum_of_subset_of_nonneg hE (fun x hx _ => h.nonneg x hx))
    (Finset.sum_le_sum_of_subset_of_nonneg hF (fun x hx _ => h.nonneg x hx))
    (Finset.sum_nonneg fun y hy => h.nonneg y (hF hy)) (Finset.sum_nonneg h.nonneg)

/-- Both windows have size at least `N` and the total window at most
`2 N`. The factor `N` cancels against the residence scale `N t`. -/
theorem Time.lower (h : Time μ b E F S W w) (hE : E ⊆ S) (hF : F ⊆ S)
    (hn : 0 < N) (ht : 0 < t) (ha : 0 ≤ a) (hc : 0 < c) (hm : 0 < M)
    (he : N ≤ E.card) (hf : N ≤ F.card) (hs : S.card ≤ 2 * N)
    (h₁ : ∀ x ∈ S, first μ b x < a)
    (h₂ : ∀ x ∈ E, ∀ y ∈ F, c * t^2 / 2 ≤ second μ b x y / 2)
    (h₃ : W ((∑ x ∈ S, w x)^3) ≤ M * (N*t)^3) :
    t ≤ 8 * M / c^2 * a := by
  have hu := (h.first_sum h₁).trans (mul_le_mul_of_nonneg_right hs ha)
  have hl : N * (N * (c * t^2 / 2)) ≤ W ((∑ x ∈ S, w x)^2) :=
    (mul_le_mul he (mul_le_mul_of_nonneg_right hf (by positivity))
      (by positivity) (by positivity)).trans (h.second_sum hE hF h₂)
  have hb := (pow_le_pow_left₀ (by positivity) hl 2).trans
    ((square_le h.mono (Finset.sum_nonneg h.nonneg) (by positivity) h₃).trans
      (mul_le_mul_of_nonneg_left hu (by positivity)))
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < N^4 * t^3 by positivity)
  linarith only [hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.ResidencePower
end
