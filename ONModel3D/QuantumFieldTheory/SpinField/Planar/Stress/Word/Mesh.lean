module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-! # Fixed physical configurations on the inverse-integer mesh -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (translate)
open scoped Topology

/-- A reciprocal integer mesh starting at spacing one. -/
def integerMesh (k : ℕ) : Spacing := inverseWidth k.succPNat

theorem integerMesh_vanishing : Vanishing integerMesh := by
  simpa only [Vanishing, integerMesh, inverseWidth, Nat.succPNat_coe, Nat.cast_succ, one_div]
    using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

theorem resolution_inverseWidth (R : ℕ+) : resolution (inverseWidth R) = R.val := by
  simp only [resolution, inverseWidth, inv_inv, round_natCast, Int.toNat_natCast]

theorem position_inverseWidth (R : ℕ+) (x : Site) :
    position (inverseWidth R) (R.val • x) = (fun i => (x i : ℝ)) := by
  funext i
  have hr : (R.val : ℝ) ≠ 0 := (Nat.cast_pos.mpr R.pos).ne'
  simp only [position, inverseWidth, Pi.smul_apply, nsmul_eq_mul, Int.cast_mul,
    Int.cast_natCast, inv_mul_cancel_left₀ hr]

theorem position_neg_site (a : Spacing) (x : Site) :
    position a (-x) = -position a x := by
  funext i
  simp [position]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {a : ℕ → Spacing} {C : Correlations} {n : ℕ}

/-- The separated limit evaluated along a tuple whose physical centers stay fixed.
The tuple is allowed to use different slots and widths. -/
theorem tendsto_word_fixed (h : Separated ν Δ B z D C a) {s : Fin n → Slot}
    (hs : ∀ i, Allowed D a (s i)) (x : ℕ → Fin n → Site) (y : Config 2 n)
    (hy : Function.Injective y) (hx : ∀ k, position (a k) ∘ x k = y) :
    Tendsto (fun k => word ν Δ B z D (a k) k s (x k)) atTop
      (𝓝 ((∏ i, coefficient D (s i)) * C n (label ∘ s) y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h n s hs [] {y} isCompact_singleton
    (fun y' hy' => (Set.mem_singleton_iff.mp hy').symm ▸ hy) ε hε] with k hk
  rw [Real.dist_eq]
  simpa only [hx k, differences, derivatives, List.foldr_nil]
    using hk (x k) (Set.mem_singleton_iff.mpr (hx k))

variable (ν Δ B z D)

/-- Exact two-spin word. The magnetic unit is that of the current spacing. -/
theorem word_spin_pair (b : Spacing) (k : ℕ) (x : Site) :
    word ν Δ B z D b k ![.spin 0, .spin 0] ![x, -x] =
      (z b).val ^ 2 * ∫ σ, (σ x).val 0 * (σ (-x)).val 0 ∂ν.toMeasure := by
  rw [word, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    simp only [Fin.prod_univ_two]
    change ((z b).val * (σ (x + 0)).val 0) * ((z b).val * (σ (-x + 0)).val 0) =
      (z b).val ^ 2 * ((σ x).val 0 * (σ (-x)).val 0)
    rw [add_zero, add_zero]
    ring

/-- Exact word for a probe and its two opposite magnetic tests. -/
theorem word_probe_pair (b : Spacing) (k : ℕ) (c : Part) (X : Observable) (x : Site) :
    word ν Δ B z D b k ![.probe c X, .spin 0, .spin 0] ![0, x, -x] =
      (z b).val ^ 2 * (multiplier D b c *
        ∫ σ, X σ * ((σ x).val 0 * (σ (-x)).val 0) ∂ν.toMeasure) := by
  have hz (σ : SpinConfiguration 2) : translate 0 σ = σ := by
    funext i
    simp [translate]
  rw [word, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun σ => by
    simp only [Fin.prod_univ_three]
    change multiplier D b c * X (translate 0 σ) *
      ((z b).val * (σ (x + 0)).val 0) * ((z b).val * (σ (-x + 0)).val 0) =
        (z b).val ^ 2 * (multiplier D b c * (X σ * ((σ x).val 0 * (σ (-x)).val 0)))
    rw [hz, add_zero, add_zero]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
