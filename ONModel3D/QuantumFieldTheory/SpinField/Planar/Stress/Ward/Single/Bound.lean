module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitControl
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Regular

/-! The pure magnetic four-point profile controls the single-stress
shell even though the auxiliary ordered kernel has no positivity assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace WardFlux.Single

open QFTInfra.CFT Stress.Geometry
open Critical.Interaction hiding radius
open Shear.Single (ordered ordered_spin splitting)
open Scaling NonGaussian Insertion.Wick QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {n j k : ℕ} {u x : Point 2} {y : Config 2 n} {A : Tensor}

open Insertion.Radial

variable {r : ℝ} {a : Fin n} {e : Equiv.Perm (Fin n)}

theorem ordered_magnetic (K : Kernel 2) (Δ B : ℝ) (m : ℕ) (l : Fin m → Fin 2)
    (x : Config 2 m) (_hx : Function.Injective x) :
    ordered K Δ B m (.inl ∘ l) x = K m l x := congrFun (ordered_spin K Δ B m l) x

private theorem limiting_error {G : ScalarStressKernel 2 (Fin 2)} (hp : HasPointSplitting G Δ B)
    {A : Tensor} (hA : A.IsSymm) (hr : 0 < r) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun u => Real.sqrt |difference G Δ B A (r*t) (r*u)|)
      (𝓝[>] 0) (𝓝 (profileError G Δ B A (r*t))) := by
  have h₁ := (profile_tendsto hp hA A).comp (tendsto_width_square hr)
  have h₂ := (profile_tendsto hp hA A).comp ((tendsto_width (mul_pos hr ht)).comp
    (tendsto_width hr))
  have h := ((h₁.const_add (profile G Δ B A A ((r*t)^2))).sub (h₂.const_mul 2)).abs.sqrt
  simp only [Function.comp_def, mul_comm (r*t), show ∀ a b : ℝ, a+b-2*b = a-b from by
    intros; ring] at h
  exact h

theorem ordered_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ)
    (hr : 1 ≤ r) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) {A : Tensor} (hA : A.IsSymm) :
    |(ordered K Δ B) (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
      Real.sqrt |profileLimit (ordered K Δ B) Δ B A A| * r^3 *
        (magneticCount Δ n * magneticWeight Δ e y) := by
  have hp := splitting hν hS h B
  have hr' := zero_lt_one.trans_le hr
  have hlim := (profile_tendsto hp hA A).comp (tendsto_width_square hr')
  refine le_of_tendsto_of_tendsto (hp n _ _ _ (exterior_cons hy hd) A hA).abs
    ((hlim.abs.sqrt.mul_const _).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, narrow_width hr'] with t ht ht'
  exact split_magnetic_profile hν hS h (fun m l x _ =>
    congrFun (magneticExtension_spin K m l) x) (magneticExtension_conformal hν hS h) hr ht ht' l ha he hy hd A B

theorem ordered_error (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ)
    (hr : 1 ≤ r) {t : ℝ} (ht : 0 < t) (ht' : r*t < 1) (l : Fin n → Fin 2)
    (ha : Nearest x y a) (he : Last e a) (hy : Function.Injective y)
    (hd : ∀ i, 2 ≤ r * radius (y i - x)) {A : Tensor} (hA : A.IsSymm) :
    |splitStress (ordered K Δ B) Δ B t A x (.inl ∘ l) y -
      (ordered K Δ B) (n+1) (Fin.cons (.inr A) (.inl ∘ l)) (Fin.cons x y)| ≤
      profileError (ordered K Δ B) Δ B A (r*t) * r^3 * (magneticCount Δ n * magneticWeight Δ e y) := by
  have hp := splitting hν hS h B
  have hr' := zero_lt_one.trans_le hr
  have hlim := limiting_error hp hA hr' ht
  refine le_of_tendsto_of_tendsto ((hp n _ _ _ (exterior_cons hy hd) A hA).const_sub _).abs
    ((hlim.mul_const _).mul_const _) ?_
  filter_upwards [self_mem_nhdsWithin, narrow_width hr'] with u hu hu'
  exact split_magnetic_sub_profile hν hS h (fun m l x _ =>
    congrFun (magneticExtension_spin K m l) x) (magneticExtension_conformal hν hS h) hr ht ht' hu hu' l ha he hy hd A B

theorem ordered_scaledEntry (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ) (hv : Conserved K Δ B)
    (j : ℕ) (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    ∃ C : ℝ, ∀ k, j ≤ k → ∀ y : Config 2 n, Apart j y →
      ∀ u ∈ unitShell, |scaledEntry (ordered K Δ B) l y i a b k u| ≤ C := by
  let A : Tensor := Splitting.symmetricPart (Matrix.single a b 1)
  let Z := Real.sqrt |Insertion.Radial.profileLimit (ordered K Δ B) Δ B A A|
  let U := (1 + (n:ℝ) * width j ^ (-2*Δ))^n
  refine ⟨Z * 8 * (magneticCount Δ n * U), fun k hjk y hy u hu => ?_⟩
  let x := y i + width k • u
  obtain ⟨c, hnear⟩ := exists_nearest x y (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨e, he⟩ := exists_last c
  have hw := width_pos k
  have h₁ : width k ≤ 1 := by simpa [width] using width_antitone (Nat.zero_le k)
  have hr : 1 ≤ 2 / width k := (one_le_div hw).mpr (h₁.trans one_le_two)
  have hd := unit_separation (hy.mono hjk) i hu
  have hb := ordered_bound hν hS h B hr l hnear he hy.injective hd
    (Splitting.symmetricPart_symm (Matrix.single a b 1))
  rw [Splitting.head_symmetric (model_conserved hν hS h hv) (exterior_cons hy.injective hd)] at hb
  have hc := magneticCount_pos Δ n
  have hz : 0 ≤ Z := Real.sqrt_nonneg _
  rw [scaledEntry, abs_mul, abs_of_pos (pow_pos hw 3)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  calc
    _ = Z * 8 * (magneticCount Δ n * magneticWeight Δ e y) := by
      unfold Z A
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (weight_bound (by linarith [h.lower]) hy _) hc.le) (by positivity)

theorem ordered_control (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (B : ℝ) (hv : Conserved K Δ B) :
    UnitControl (ordered K Δ B) := by
  intro m l i a b L hL hd
  obtain ⟨j, hj⟩ := (apart_eventually hL hd).exists
  choose C hC using fun t => ordered_scaledEntry hν hS h B hv j l i t b
  obtain ⟨D, _, hD⟩ := exists_gate_bound
  let c := (∑ t, C t * D) * 2
  have hi : Integrable (unitShell.indicator (fun _ => c)) :=
    (integrableOn_const unitShell_compact.measure_lt_top.ne).integrable_indicator
      unitShell_compact.measurableSet
  refine ⟨_, hi, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy u
  by_cases hu : u ∈ unitShell
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, affineDensity, abs_mul]
    have hsum : |∑ t, scaledEntry (ordered K Δ B) l y i t b k u * unitPartial t u| ≤ ∑ t, C t * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      have hc := hC t k hk y (hj y hy) u hu
      have hh : |unitPartial t u| ≤ D := by
        simpa only [unitPartial, width, pow_zero, inv_one, div_one] using (hD 0 0 u t)
      exact mul_le_mul hc hh (abs_nonneg _) ((abs_nonneg _).trans hc)
    refine mul_le_mul hsum ?_ (abs_nonneg _) ((abs_nonneg _).trans hsum)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u a).trans (unitShell_bounds hu).2.1
  simp only [affineDensity_off (ordered K Δ B) l y i a b k hu, norm_zero, Set.indicator_of_notMem hu, le_refl]

end WardFlux.Single

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
