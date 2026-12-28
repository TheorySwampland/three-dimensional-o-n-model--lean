module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell

/-!
# A square-integrable representative of a smeared vector

Integrate the local samples against a bounded continuous density. The
result is a function near the support of the density. Its norm grows with
the power 4/5 of the inverse radius and the root of the volume of the
support, and it reproduces the smeared readings at larger distance.
-/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (HasProducts)
open Stress Stress.Shear.Net
open Stress.Shear.Net.Window (Atom Interior raw placed reflected radial contraction total)
open Stress.Shear.Positive (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open scoped Topology RealInnerProductSpace
open Stress.Shear.Net.Packet (gram inner_eq)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {C : ℝ}
    {hm : HasProducts μ} {v : Fin 3 → Magnetic K Δ} {A : Fin 3 → Spacing → Spacing → Point 2 → Space μ}


/-- An integral with values in a closed subspace stays there. -/
theorem integral_mem_closed {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace X] {ρ : Measure X} {Q : Submodule ℝ H}
    (hQ : IsClosed (Q : Set H)) {f : X → H} (hf : Integrable f ρ) (hm : ∀ x, f x ∈ Q) :
    ∫ x, f x ∂ρ ∈ Q := by
  have : CompleteSpace Q := hQ.completeSpace_coe
  rw [← Submodule.starProjection_eq_self_iff, ← Q.starProjection.integral_comp_comm hf]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    Submodule.starProjection_eq_self_iff.mpr (hm x))

/-- The union of the balls of radius r around a set. -/
@[expose] def collar (T : Set (Point 2)) (r : ℝ) : Set (Point 2) := ⋃ x ∈ T, disk x r

/-- A bounded continuous density carried by a compact set. -/
structure Density (T : Set (Point 2)) (κ : ℝ) (k : Fin 3 → Point 2 → ℝ) : Prop where
  compact : IsCompact T
  nonneg : 0 ≤ κ
  continuous : ∀ i, Continuous (k i)
  support : ∀ i x, x ∉ T → k i x = 0
  bound : ∀ i x, |k i x| ≤ κ

/-- The smeared reading of a function. -/
@[expose] def smeared (K : Kernel 2) (hm : HasProducts μ) (Δ : ℝ) (v : Fin 3 → Magnetic K Δ)
    (r : Spacing) (k : Fin 3 → Point 2 → ℝ) (F : Space μ) : ℝ :=
  ∑ i, ∫ x, k i x * value K hm Δ (v i) r F x

theorem Density.integrable {T : Set (Point 2)} {κ : ℝ} {k : Fin 3 → Point 2 → ℝ}
    (hk : Density T κ k) (i : Fin 3) {u : Point 2 → ℝ} (hu : ContinuousOn u T) :
    Integrable fun x => k i x * u x := by
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).mp
    (((hk.continuous i).continuousOn.mul hu).integrableOn_compact hk.compact)
  by_contra hn
  exact hx (show k i x * u x = 0 by rw [hk.support i x hn, zero_mul])

theorem exists_smear (hA : Sampler K hm Δ v 402 C A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ) {D : VectorKernel}
    (hD : Neutral K Δ D v) (hC : 0 ≤ C) (B : ℝ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (r : Spacing), r.val ≤ 1 → ∀ (T : Set (Point 2)) (κ : ℝ)
      (k : Fin 3 → Point 2 → ℝ), T ⊆ Metric.closedBall 0 B → Density T κ k →
      ∃ Z ∈ regionSpace hm (collar T r.val),
        ‖Z‖ ≤ C' * κ * r.val ^ (-(4 / 5) : ℝ) * √(volume.real T) ∧
        ∀ U : Set (Point 2), IsOpen U → T ⊆ clear U r → ∀ F ∈ regionSpace hm U,
          |smeared K hm Δ v r k F - ⟪Z,F⟫| ≤ C' * κ * r.val ^ 2 * volume.real T * ‖F‖ := by
  let V := ∑ i, ‖v i‖
  have hV (i) : ‖v i‖ ≤ V := Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i)
  have hV₀ : 0 ≤ V := (norm_nonneg _).trans (hV 0)
  let C₁ := 6 * C ^ 2 + 16 * C * V + 3 * C ^ 2
  have hC₁ : 0 ≤ C₁ := by positivity
  let L := ∫ u in Metric.closedBall (0 : Point 2) (2 * B), singular u
  have hL : 0 ≤ L := integral_nonneg fun u => singular_nonneg u
  refine ⟨3 * √(C₁ * L) + 3 * C + 1, by positivity, fun r hr T κ k hTB hk => ?_⟩
  have hr₀ : 0 < r.val := r.property
  have hκ := hk.nonneg
  let g (i : Fin 3) (x : Point 2) : Space μ := k i x • A i r (tune r) x
  have hg (i) : Integrable (g i) := by
    refine Continuous.integrable_of_hasCompactSupport
      ((hk.continuous i).smul (hA.continuous i r (tune r))) ?_
    exact HasCompactSupport.intro hk.compact fun x hx => by
      simp only [g, hk.support i x hx, zero_smul]
  let Z := ∑ i, ∫ x, g i x
  let q := r.val ^ (-(4 / 5) : ℝ)
  have hq : 0 ≤ q := Real.rpow_nonneg hr₀.le _
  have hq2 : r.val ^ (-(8 / 5) : ℝ) = q ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr₀.le]
    norm_num
  have hvol : 0 ≤ volume.real T := measureReal_nonneg
  obtain ⟨hw, hwi⟩ := singular_double hk.compact.measurableSet hTB
  have hpair (i j : Fin 3) : |⟪∫ x, g i x,∫ x, g j x⟫| ≤
      κ ^ 2 * (C₁ * q ^ 2) * (volume.real T * L) := by
    rw [inner_eq (hg i) (hg j)]
    refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
      (Eventually.of_forall fun _ => abs_nonneg _) (hw.const_mul (κ ^ 2 * (C₁ * q ^ 2))) ?_).trans_eq
        (by rw [integral_const_mul, hwi]))
    have hoff := Scaling.Collision.ae_ne
    rw [Measure.volume_eq_prod] at hoff
    filter_upwards [hoff] with p hp
    simp only [gram, g, real_inner_smul_left, real_inner_smul_right, abs_mul]
    by_cases h₁ : p.1 ∈ T
    · by_cases h₂ : p.2 ∈ T
      · have hb : -p.1 + p.2 ∈ Metric.closedBall (0 : Point 2) (2 * B) := by
          have e₁ := mem_closedBall_zero_iff.mp (hTB h₁)
          have e₂ := mem_closedBall_zero_iff.mp (hTB h₂)
          rw [mem_closedBall_zero_iff]
          have := norm_add_le (-p.1) p.2
          rw [norm_neg] at this
          linarith only [this, e₁, e₂]
        rw [Set.indicator_of_mem h₁, Set.indicator_of_mem hb, Pi.one_apply, one_mul]
        have hs := hA.pair hν hS h hD hC hV i j hr hp
        have hsym : singular (p.1 - p.2) = singular (-p.1 + p.2) := by
          rw [singular, singular, ← norm_neg (p.1 - p.2), neg_sub, neg_add_eq_sub]
        rw [hsym, hq2] at hs
        have hrest : 0 ≤ C₁ * q ^ 2 * singular (-p.1 + p.2) :=
          mul_nonneg (by positivity) (singular_nonneg _)
        calc
          _ ≤ κ * (κ * (C₁ * q ^ 2 * singular (-p.1 + p.2))) :=
            mul_le_mul (hk.bound j _) (mul_le_mul (hk.bound i _) hs (abs_nonneg _) hκ)
              (by positivity) hκ
          _ = _ := by ring
      · simp only [hk.support j _ h₂, abs_zero, zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
          (Set.indicator_nonneg (fun _ _ => singular_nonneg _) _))
    · simp only [hk.support i _ h₁, abs_zero, zero_mul, mul_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Set.indicator_nonneg (fun _ _ => singular_nonneg _) _))
  refine ⟨Z, ?_, ?_, fun U hU hTU F hF => ?_⟩
  · refine Submodule.sum_mem _ fun i _ => integral_mem_closed isClosed_closure (hg i) fun x => ?_
    by_cases hx : x ∈ T
    · exact Submodule.smul_mem _ _ (regionSpace_mono hm (fun y hy => Set.mem_biUnion hx hy)
        (hA.local' i r (tune r) (tune_le hr) x))
    · simp only [g, hk.support i x hx, zero_smul]
      exact Submodule.zero_mem _
  · have hsq : ‖Z‖ ^ 2 ≤ (3 * √(C₁ * L) * κ * q * √(volume.real T)) ^ 2 := by
      have hsum : ‖Z‖ ^ 2 ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, κ ^ 2 * (C₁ * q ^ 2) * (volume.real T * L) := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => ?_))
        rw [inner_sum]
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hpair i j)
      refine hsum.trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hvol]
      push_cast
      ring
    refine ((pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq).trans ?_
    have hrest : 0 ≤ κ * q * √(volume.real T) := by positivity
    change _ ≤ (3 * √(C₁ * L) + 3 * C + 1) * κ * q * √(volume.real T)
    nlinarith only [hrest, mul_nonneg hC hrest]
  · have hread (i) : ContinuousOn (value K hm Δ (v i) r F) T :=
      (value_continuous hν hS h hm hD i hU hF).mono hTU
    have hin (i) : ⟪∫ x, g i x,F⟫ = ∫ x, k i x * ⟪A i r (tune r) x,F⟫ := by
      rw [real_inner_comm, ← integral_inner (hg i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [g, real_inner_smul_right, real_inner_comm F]
    have hint (i) : Integrable fun x => k i x * ⟪A i r (tune r) x,F⟫ :=
      hk.integrable i ((hA.continuous i r (tune r)).inner continuous_const).continuousOn
    have hone : Integrable (T.indicator fun _ : Point 2 => (1 : ℝ)) :=
      (integrable_indicator_iff hk.compact.measurableSet).mpr
        (integrableOn_const hk.compact.measure_lt_top.ne)
    have hterm (i) : |(∫ x, k i x * value K hm Δ (v i) r F x) - ⟪∫ x, g i x,F⟫| ≤
        κ * C * r.val ^ 2 * volume.real T * ‖F‖ := by
      rw [hin, ← integral_sub (hk.integrable i (hread i)) (hint i)]
      refine (abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (Eventually.of_forall fun _ => abs_nonneg _)
        (hone.const_mul (κ * (C * r.val ^ 2 * ‖F‖))) (Eventually.of_forall fun x => ?_))).trans_eq ?_
      · dsimp only
        by_cases hx : x ∈ T
        · rw [Set.indicator_of_mem hx, mul_one, ← mul_sub, abs_mul]
          have he := hA.reads i r (tune r) (tune_le hr) x F (mem_outer hm Δ hF (hTU hx))
          rw [tune_pow, show ((402 : ℝ) - 2) / 100 = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, mul_assoc C, show (r.val ^ 2)⁻¹ * r.val ^ 4 = r.val ^ 2 by
              field_simp] at he
          rw [abs_sub_comm] at he
          exact mul_le_mul (hk.bound i x) he (abs_nonneg _) hκ
        · rw [hk.support i x hx]
          simp [hx]
      · rw [integral_const_mul, integral_indicator hk.compact.measurableSet, setIntegral_const,
          smul_eq_mul, mul_one]
        ring
    have htot : |smeared K hm Δ v r k F - ⟪Z,F⟫| ≤
        ∑ _ : Fin 3, κ * C * r.val ^ 2 * volume.real T * ‖F‖ := by
      rw [smeared, sum_inner, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hterm i)
    refine htot.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hrest : 0 ≤ κ * r.val ^ 2 * volume.real T * ‖F‖ := by positivity
    have hroot := Real.sqrt_nonneg (C₁ * L)
    push_cast
    nlinarith only [hrest, mul_nonneg hroot hrest]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
