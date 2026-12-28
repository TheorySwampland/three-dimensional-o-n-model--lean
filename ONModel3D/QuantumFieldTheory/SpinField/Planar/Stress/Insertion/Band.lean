module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.OrderedIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Band

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff

open Scaling NonGaussian NonGaussian.Pairing
open QFTInfra.Field.CorrelationFunction

namespace Insertion

/-! At a fixed exclusion distance from the stress center there is one
integrable majorant for all sufficiently small widths. This removes the
entire magnetic collision band before the center cutoff is changed. -/

open Radial
open Scaling.Collision (powerKernel)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
  {G : ScalarStressKernel 2 (Fin 2)} {n : ℕ} {r : ℝ}

variable {A : Point 2 → Tensor} {f : Fin n → SpinTest 2}

theorem centerMask_distance {j : ℕ} {x : Point 2} {y : Config 2 n}
    (hne : centerMask n j (Fin.cons x y) ≠ 0) (i : Fin n) :
    2 ≤ (2 * (2 : ℝ)^j) * radius (y i - x) := by
  rw [centerMask_cons] at hne
  have hi := Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ i)
  have hq : 1 < ((2 : ℝ)^j)^2 * radius (x - y i)^2 :=
    lt_of_not_ge fun hh => hi (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hh))
  rw [← Geometry.radius_neg (x - y i), neg_sub, ← mul_pow] at hq
  have hp : 0 ≤ radius (y i - x) := Real.sqrt_nonneg _
  have ha : 1 < (2 : ℝ)^j * radius (y i - x) :=
    (sq_lt_sq₀ zero_le_one (by positivity)).mp (by rwa [one_pow])
  linarith

/-- Domination holds even when all the magnetic tests share the same support. -/
theorem center_dominator (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hp : ProfilesConverge G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) (j : ℕ) :
    ∃ b : Point 2 × Config 2 n → ℝ, Integrable b ∧
      (∀ p, 0 ≤ b p) ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ᵐ p : Point 2 × Config 2 n,
        ‖centerMask n j (Fin.cons p.1 p.2) * splitDensity G Δ B f A ε p‖ ≤ b p := by
  obtain ⟨C, hC, δ, hδ, hu⟩ := density_ordered hν hS h hG hc hp hf hA
  let r := 2 * (2 : ℝ)^j
  have hr : 0 < r := by unfold r; positivity
  let L := testSupport f A
  have hL : IsCompact L := testSupport_compact hf hA
  have hΔ := (show (0 : ℝ) < 1 / 2 by norm_num).trans h.lower
  have hΔ' := h.upper.trans (by norm_num : (3 : ℝ) / 4 < 3/2)

  let P := fun p : Point 2 × Config 2 n => C * r^3 * orderedWeight Δ p.1 p.2
  have hb : IntegrableOn P L :=
    (orderedWeight_integrableOn hΔ hΔ' hL).const_mul _
  have hP (p) : 0 ≤ P p :=
    mul_nonneg (by positivity) (orderedWeight_nonneg _ _ _)
  refine ⟨L.indicator P, hb.integrable_indicator hL.measurableSet,
    fun p => Set.indicator_nonneg (fun a _ => hP a) p, ?_⟩
  filter_upwards [self_mem_nhdsWithin,
    ((tendsto_width hr).mono_right nhdsWithin_le_nhds).eventually_lt_const hδ] with ε hε he
  filter_upwards [ae_injective_cons n] with p hi
  by_cases hmem : p ∈ L
  · rw [Set.indicator_of_mem hmem]
    by_cases hz : centerMask n j (Fin.cons p.1 p.2) = 0
    · rw [hz, zero_mul, norm_zero]; exact hP p
    have hd := centerMask_distance hz
    have hu' := hu r hr ε hε he p hmem (Fin.cons_injective_iff.mp hi).2 hd
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (centerMask_mem_Icc _ _ _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (centerMask_mem_Icc _ _ _).2).trans hu'
  · rw [Set.indicator_of_notMem hmem, splitDensity_outside G Δ B ε hmem, mul_zero, norm_zero]

private theorem integral_band {b : Point 2 × Config 2 n → ℝ}
    (hi : Integrable b) (hn : ∀ p, 0 ≤ b p) :
    let e := fun r (p : Point 2 × Config 2 n) => (1 - pairMask n r p.2) * b p
    (∀ r, Integrable (e r)) ∧ Tendsto (fun r => ∫ p, e r p) atTop (𝓝 0) := by
  intro e
  have hm (r) : Integrable (e r) := by
    have hc : Continuous (fun p : Point 2 × Config 2 n => 1 - pairMask n r p.2) :=
      continuous_const.sub ((pairMask_smooth n r).continuous.comp continuous_snd)
    refine hi.bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (pairMask_mem_Icc _ _ _).2)]
    exact sub_le_self _ (pairMask_mem_Icc _ _ _).1
  refine ⟨hm, ?_⟩
  have ht : ∀ᵐ p : Point 2 × Config 2 n, Tendsto (fun r => e r p) atTop (𝓝 0) := by
    filter_upwards [ae_injective_cons n] with p hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [pairMask_eventually_one (Fin.cons_injective_iff.mp hp).2] with r hr
    simp [e, hr]
  have hd (r) : ∀ᵐ p, ‖e r p‖ ≤ b p := by
    refine Eventually.of_forall fun p => ?_
    rw [show e r p = (1 - pairMask n r p.2) * b p from rfl,
      Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (pairMask_mem_Icc _ _ _).2) (hn p))]
    exact mul_le_of_le_one_left (hn p) (sub_le_self _ (pairMask_mem_Icc _ _ _).1)
  simpa using tendsto_integral_of_dominated_convergence (F := e) (f := fun _ => 0)
    b (fun r => (hm r).aestronglyMeasurable) hi hd ht

/-- The band estimate uses only the four-spin profile limit. It is
available before any mixed or smeared insertion is chosen. -/
theorem splitBand_of_profiles (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hp : ProfilesConverge G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    SplitBand G Δ B f A := by
  intro j ε hε
  obtain ⟨b, hbi, hb₀, hb⟩ := center_dominator hν hS h hG hc hp hf hA j
  obtain ⟨hi, ht⟩ := integral_band hbi hb₀
  filter_upwards [ht.eventually_lt_const hε] with r hr
  filter_upwards [hb] with t hh
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi r) ?_).trans_lt hr
  filter_upwards [hh] with p hp'
  have hu : magneticBand n j r (Fin.cons p.1 p.2) =
      (1 - pairMask n r p.2) * centerMask n j (Fin.cons p.1 p.2) := by
    rw [magneticBand, Fin.tail_cons, mul_comm]
  rw [hu, mul_assoc, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (pairMask_mem_Icc _ _ _).2)]
  exact mul_le_mul_of_nonneg_left hp' (sub_nonneg.mpr (pairMask_mem_Icc _ _ _).2)

theorem splitBand (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ m (l : Fin m → Fin 2) (z : Config 2 m), Function.Injective z →
      G m (.inl ∘ l) z = K m l z)
    (hc : G.IsConformal (fun _ => Δ)) (hs : HasPointSplitting G Δ B)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (hA : IsWindow A) :
    SplitBand G Δ B f A :=
  splitBand_of_profiles hν hS h hG hc (profiles_of_splitting hs) hf hA

end Insertion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
