module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.UnitShell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.MagneticLimit

/-! A uniform compact bound for the rescaled affine flux. The parity
estimate removes the nearest-leg singularity, so the majorant on the
unit annulus has no dependence on its original radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation Filter MeasureTheory
open scoped Topology

namespace WardFlux

open QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian Insertion.Wick Stress.Geometry
open QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n j k : ℕ} {u : Point 2}
  {y : Config 2 n} {A : Tensor}

theorem unit_separation (hy : Apart k y) (i : Fin n) (hu : u ∈ unitShell) :
    ∀ a, 2 ≤ 2 / width k * radius (y a - (y i + width k • u)) := by
  have hp := width_pos k
  have hx : y i + width k • u ∈ Metric.closedBall (y i) (2 * width k) := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul_of_nonneg hp.le,
      mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (unitShell_bounds hu).2.1 hp.le
  intro a
  rw [div_mul_eq_mul_div, le_div_iff₀ hp]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  by_cases ha : i = a
  · subst a
    rw [← radius_neg, neg_sub, add_sub_cancel_left, radius_smul hp.le]
    exact le_mul_of_one_le_right hp.le (unitShell_bounds hu).1
  have he := hy.other ha hx
  rw [dist_comm] at he
  exact (show width k ≤ dist (y a) (y i + width k • u) by linarith).trans (radius_dist _ _)

theorem weight_bound (hΔ : 0 < Δ) (hy : Apart j y) (e : Equiv.Perm (Fin n)) :
    magneticWeight Δ e y ≤ (1 + (n:ℝ) * width j ^ (-2 * Δ)) ^ n := by
  have hp := width_pos j
  unfold magneticWeight
  rw [← Fin.prod_const n (1 + (n:ℝ) * width j ^ (-2 * Δ))]
  refine Finset.prod_le_prod₀ (fun _ _ => magneticVertex_nonneg _ _ _ _) fun i _ => ?_
  refine add_le_add le_rfl ?_
  refine (Finset.sum_le_sum (g := fun _ => width j ^ (-2 * Δ)) fun a ha => ?_).trans ?_
  · have h := hy i a (fun he => (Finset.mem_filter.mp ha).2.ne (congrArg e he))
    exact Real.rpow_le_rpow_of_nonpos hp
      ((show width j ≤ dist (y i) (y a) by linarith).trans (radius_dist _ _))
      (by linarith)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))) (by positivity)

theorem scaledEntry_uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B)
    (j : ℕ) (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) :
    ∃ C : ℝ, ∀ k, j ≤ k → ∀ y : Config 2 n, Apart j y →
      ∀ u ∈ unitShell, |scaledEntry G l y i a b k u| ≤ C := by
  let A : Tensor := Splitting.symmetricPart (Matrix.single a b 1)
  let Z := Real.sqrt |Insertion.Radial.profileLimit G Δ B A A|
  let U := (1 + (n:ℝ) * width j ^ (-2*Δ))^n
  refine ⟨Z * 8 * (magneticCount Δ n * U), fun k hjk y hy u hu => ?_⟩
  let x := y i + width k • u
  obtain ⟨c, hnear⟩ := exists_nearest x y (Nat.zero_lt_of_lt i.isLt)
  obtain ⟨e, he⟩ := exists_last c
  have hw := width_pos k
  have h₁ : width k ≤ 1 := by simpa [width] using width_antitone (Nat.zero_le k)
  have hr : 1 ≤ 2 / width k := (one_le_div hw).mpr (h₁.trans one_le_two)
  have hd := unit_separation (hy.mono hjk) i hu
  have hb := magnetic_bound hν hS h hG hg hp hr l hnear he hy.injective hd
    (Splitting.symmetricPart_symm (Matrix.single a b 1))
  rw [Splitting.head_symmetric hg.stress (exterior_cons hy.injective hd)] at hb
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

/-- An integrable envelope on the fixed unit shell, uniform in all
magnetic positions in any compact subset of the distinct locus. -/
def UnitControl (G : ScalarStressKernel 2 (Fin 2)) : Prop :=
  ∀ n (l : Fin n → Fin 2) (i : Fin n) (a b : Fin 3) (L : Set (Config 2 n)),
    IsCompact L → (∀ y ∈ L, Function.Injective y) →
    ∃ F : Point 2 → ℝ, Integrable F ∧
      ∀ᶠ k in atTop, ∀ y ∈ L, ∀ u, ‖affineDensity G l y i a b k u‖ ≤ F u

theorem unitControl_of_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hg : G.IsConformal (fun _ => Δ)) (hp : HasPointSplitting G Δ B) :
    UnitControl G := by
  intro m l i a b L hL hd
  obtain ⟨j, hj⟩ := (apart_eventually hL hd).exists
  choose C hC using fun t => scaledEntry_uniform hν hS h hG hg hp j l i t b
  obtain ⟨D, _, hD⟩ := exists_gate_bound
  let c := (∑ t, C t * D) * 2
  have hi : Integrable (unitShell.indicator (fun _ => c)) :=
    (integrableOn_const unitShell_compact.measure_lt_top.ne).integrable_indicator
      unitShell_compact.measurableSet
  refine ⟨_, hi, ?_⟩
  filter_upwards [eventually_ge_atTop j] with k hk y hy u
  by_cases hu : u ∈ unitShell
  · rw [Set.indicator_of_mem hu, Real.norm_eq_abs, affineDensity, abs_mul]
    have hsum : |∑ t, scaledEntry G l y i t b k u * unitPartial t u| ≤ ∑ t, C t * D := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      rw [abs_mul]
      have hc := hC t k hk y (hj y hy) u hu
      have hh : |unitPartial t u| ≤ D := by
        simpa only [unitPartial, width, pow_zero, inv_one, div_one] using (hD 0 0 u t)
      exact mul_le_mul hc hh (abs_nonneg _) ((abs_nonneg _).trans hc)
    refine mul_le_mul hsum ?_ (abs_nonneg _) ((abs_nonneg _).trans hsum)
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm u a).trans (unitShell_bounds hu).2.1
  simp only [affineDensity_off G l y i a b k hu, norm_zero, Set.indicator_of_notMem hu, le_refl]

end WardFlux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
