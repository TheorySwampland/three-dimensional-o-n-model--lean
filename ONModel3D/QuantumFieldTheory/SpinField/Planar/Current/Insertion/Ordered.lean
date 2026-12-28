module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Radial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Wick.Norm

/-! Pointwise bounds for a narrow pair in the presence of arbitrarily close
spectators. The four-point profile controls the width and the ordered product
carries all magnetic singularities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Stress Stress.Geometry Stress.Insertion Stress.Insertion.Radial
open Filter MeasureTheory
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B r ε : ℝ} {v : Point 2} {n : ℕ}

theorem scale_two (hr : 0 < r) (Δ : ℝ) (n : ℕ) :
    r⁻¹ ^ (-(n : ℝ) * Δ - 2) = r ^ 2 * (r ^ Δ) ^ n := by
  rw [← Real.rpow_neg_eq_inv_rpow, ← Real.rpow_mul_natCast hr.le,
    ← Real.rpow_natCast r 2, ← Real.rpow_add hr]
  congr 1
  push_cast
  ring

/-- At any admissible scale the width enters only through the profile. -/
theorem pair_profile (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (B : ℝ) (hv : radius v = 1)
    (hr : 0 < r) (hε : 0 < ε) (hε' : r * ε < 1) (p : Point 2) (l : Fin n → Fin 2)
    (y : Config 2 n) (hy : Function.Injective y) (hd : ∀ i, 2 ≤ r * radius (y i - p)) :
    |pair K Δ B ε v p l y| ≤
      Real.sqrt (profile K Δ B v ((r * ε) ^ 2)) * Wick.count n * r ^ 2 *
        orderedWeight Δ p y := by
  have hc := magneticExtension_conformal hν hS h
  have hd' := Wick.exterior hr hd
  have hq := profile_nonneg hc h.primary hv B (mul_pos hr hε) hε'
  have hh := pair_sq_le hc h.primary hv (mul_pos hr hε) hε' B l
    (magnify_injective hr (p := (p, y)) hy) hd'
  have hn := Wick.majorant_le hν hS h
    (fun m a x _ => congrFun (magneticExtension_spin K m a) x) hr p l y hy hd
  have hn' := mul_le_mul_of_nonneg_left hn hq
  have h₀ := orderedWeight_nonneg Δ p y
  have hc' := Wick.count_pos n
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs, normalized_pair h.primary hr hε hε' hv B l hy hd', scale_two hr,
    mul_pow, mul_pow]
  calc
    _ ≤ ((r ^ 2) ^ 2 * ((r ^ Δ) ^ n) ^ 2) *
        (profile K Δ B v ((r * ε) ^ 2) *
          majorant (magneticExtension K) Δ l (magnify r (p, y))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = (r ^ 2) ^ 2 * (profile K Δ B v ((r * ε) ^ 2) * (((r ^ Δ) ^ n) ^ 2 *
          majorant (magneticExtension K) Δ l (magnify r (p, y)))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hn' (sq_nonneg (r ^ 2))).trans_eq (by
      conv_rhs => rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hq]
      ring)

/-- A limit of the profile gives one constant for all widths below a fixed
fraction of the distance to the nearest spectator. -/
theorem pair_ordered (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hv : radius v = 1) (n : ℕ)
    (hl : ∃ c : ℝ, Tendsto (profile K Δ B v) (𝓝[>] 0) (𝓝 c)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ r : ℝ, 0 < r → ∀ ε : ℝ, 0 < ε → r * ε < δ →
      ∀ (p : Point 2) (l : Fin n → Fin 2) (y : Config 2 n), Function.Injective y →
        (∀ i, 2 ≤ r * radius (y i - p)) →
        |pair K Δ B ε v p l y| ≤ C * r ^ 2 * orderedWeight Δ p y := by
  obtain ⟨c, hl⟩ := hl
  have hs : Tendsto (fun t : ℝ => t ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa only [one_mul] using tendsto_width_square (r := 1) one_pos
  have hb := ((hl.comp hs).sqrt.mul_const (Wick.count n)).eventually_lt_const (lt_add_one _)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hsmall.and hb)
  have ht := Wick.count_pos n
  refine ⟨Real.sqrt c * Wick.count n + 1, by positivity, δ, hδ, ?_⟩
  intro r hr ε hε he p l y hy hd
  obtain ⟨h₁, h₂⟩ := hu (show r * ε ∈ Set.Ioo 0 δ from ⟨mul_pos hr hε, he⟩)
  exact (pair_profile hν hS h B hv hr hε h₁ p l y hy hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂.le (sq_nonneg r))
      (orderedWeight_nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
