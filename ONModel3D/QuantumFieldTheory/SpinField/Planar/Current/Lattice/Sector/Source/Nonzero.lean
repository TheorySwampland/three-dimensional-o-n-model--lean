module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Source.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Follow
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period

/-!
# The functional does not vanish on all spin words

The source pairs with its own reflection to one. Both windows are sums
of site words. The tuples with a close pair cost little and the
separated tuples are controlled by the functional, so some spin word of
distinct points has a nonzero value.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Response (mesh)
open Displacement.Fold (side pair both scale count M skew)
open Functional (Magnetic Separated)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The normalized pairing of the source with itself is one. -/
theorem Extremal.ratio_self (he : Extremal ν a b η r h A) (j : ℕ) :
    ratio ν a b r h (fun j => odds ν a b (r j)) j = 1 := by
  have hp := he.amount_pos j
  have hi : 0 < ∫ σ, odds ν a b (r j) σ * odds ν a b (r j) (σ ∘ axisReflection 2 (2 * h j))
      ∂ν.toMeasure := Real.sqrt_pos.mp hp
  have hs : amount ν a b (r j) (h j) ^ 2 =
      ∫ σ, odds ν a b (r j) σ * far ν a b (r j) (h j) σ ∂ν.toMeasure := Real.sq_sqrt hi.le
  rw [ratio, ← hs, div_self (pow_pos hp 2).ne']

/-- The source is odd in the mirror, so an odd projection doubles the pairing. -/
theorem ratio_skew (hν : IsFreeBoundaryState betaChi ν) (r h : ℕ → ℕ) {Z : ℕ → Observable}
    {j : ℕ} (hZ : IsBoundedObservable (Z j)) :
    ratio ν a b r h (fun j => skew (Z j)) j = 2 * ratio ν a b r h Z j := by
  have hF := far_bounded ν a b (r j) (h j)
  have hm := mirror_free hν (hZ.mul hF).1
  have hf : IsBoundedObservable (Displacement.Fold.flip (Z j)) := hZ.reindex _
  have hz : (∫ σ, Displacement.Fold.flip (Z j) σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) =
      -∫ σ, Z j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure := by
    refine Eq.trans ?_ (congrArg Neg.neg hm)
    rw [← integral_neg]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    change Z j (σ ∘ M) * _ = -(Z j (σ ∘ M) * far ν a b (r j) (h j) (σ ∘ M))
    rw [far_mirror]
    ring
  have hs := integral_sub ((hZ.mul hF).integrable ν) ((hf.mul hF).integrable ν)
  have he : (∫ σ, skew (Z j) σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) =
      2 * ∫ σ, Z j σ * far ν a b (r j) (h j) σ ∂ν.toMeasure := by
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans (hs.trans ?_)
    · exact sub_mul _ _ _
    · change _ - (∫ σ, Displacement.Fold.flip (Z j) σ * far ν a b (r j) (h j) σ ∂ν.toMeasure) = _
      rw [hz, sub_neg_eq_add, two_mul]
  rw [ratio, he, mul_div_assoc]
  rfl

/-- If all spin words have value zero, so does every product of windows. -/
theorem Extremal.pair_tends (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hm : Moves ν z a b r h)
    (hz : ∀ w, Magnetic w → Separated w → functional ν z a b r h w = 0)
    (p q : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      |ratio ν a b r h (fun j => pair ν (3 * r j) (3 * r j) p q) j| ≤ κ := by
  classical
  let l : Fin (p + q) → Fin 2 := Fin.append (fun _ : Fin p => 0) fun _ : Fin q => 1
  have hp : count l 0 = p := by
    rw [count, Finset.card_filter, Fin.sum_univ_add]
    simp only [l, Fin.append_left, Fin.append_right]
    simp
  have hq : count l 1 = q := by
    rw [count, Finset.card_filter, Fin.sum_univ_add]
    simp only [l, Fin.append_left, Fin.append_right]
    simp
  obtain ⟨C, hC, hc⟩ := he.ratio_bound hν ht
  obtain ⟨δ, hδ, hd⟩ := Source.near_small hν hS hl ht l
    (κ := κ / (2 * (C * 6 ^ 2))) (by positivity)
  obtain ⟨c, hc₀, hw⟩ := Source.weight_bound hν hS hl
  have hr : Tendsto r atTop atTop := tendsto_atTop_mono he.large tendsto_id
  have hn : Within r (fun j => 6 * r j) 6 (κ / (2 * (C * 6 ^ 2)))
      fun j => Source.cloud ν (3 * r j) l (Source.near δ (r j) l) := by
    refine ⟨.of_forall fun j => .of_continuous (Source.cloud_continuous ν
      (Source.near_subset _ _ _)), .of_forall fun j => ?_, ?_, .of_forall fun j => ?_, hr.eventually hd⟩
    · have hs := Source.cloud_depends ν (Source.near_subset δ (r j) l)
      rwa [show 2 * (3 * r j) = 6 * r j by ring] at hs
    · filter_upwards [hr.eventually (eventually_gt_atTop 0)] with j hj
      omega
    · push_cast
      exact le_rfl
  have h₁ := hyper_le (hc _ _ _ _ hn)
  have h₂ := Source.apart_tends he hm hz l hδ (κ := κ / (2 * c ^ (p + q))) (by positivity)
  filter_upwards [h₁, h₂, hyper_le (hr.eventually hw)] with j hj hj' hj''
  have h₃ := Source.apart_ratio (ν := ν) (a := a) (b := b) (h := h) (δ := δ) l
    (by positivity : 0 ≤ κ / (2 * c ^ (p + q))) (hj'' l) hj'
  have hs : pair ν (3 * r j) (3 * r j) p q =
      Source.cloud ν (3 * r j) l (Source.near δ (r j) l) +
        Source.cloud ν (3 * r j) l (Source.apart δ (r j) l) := by
    have h₀ := Source.cloud_pair ν (3 * r j) l
    rw [hp, hq] at h₀
    rw [← h₀]
    exact Source.cloud_split ν (Source.near_subset δ (r j) l)
  rw [Source.ratio_at ν a b r h (Z := fun j => Source.cloud ν (3 * r j) l (Source.near δ (r j) l) +
      Source.cloud ν (3 * r j) l (Source.apart δ (r j) l)) hs,
    ratio_add ν a b r h (.of_continuous (Source.cloud_continuous ν (Source.near_subset _ _ _)))
      (.of_continuous (Source.cloud_continuous ν Finset.sdiff_subset))]
  refine (abs_add_le _ _).trans ((add_le_add hj h₃).trans (le_of_eq ?_))
  field_simp
  norm_num

/-- Some spin word at distinct points has a nonzero value. -/
theorem Extremal.nonzero (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist) :
    ∃ w, Magnetic w ∧ Separated w ∧ functional ν z a b r h w ≠ 0 := by
  by_contra hn
  push Not at hn
  have hm : Moves ν z a b r h := he.moves hν hS hl ht
    ((Stress.Fixed.Gap.Screen.Period.boundedMirror hν ht).predictions hν ht)
  have h₁ := he.pair_tends hν hS hl ht hm hn (2 * a + 1) (2 * b + 1) (κ := 1 / 8) (by norm_num)
  have h₂ := he.pair_tends hν hS hl ht hm hn (2 * b + 1) (2 * a + 1) (κ := 1 / 8) (by norm_num)
  obtain ⟨j, hj, hj'⟩ := (h₁.and h₂).exists
  have hb (p q : ℕ) : IsBoundedObservable (pair ν (3 * r j) (3 * r j) p q) :=
    .of_continuous (((Displacement.Fold.pair_compare ν le_rfl p q).positive).continuous)
  have hs := he.ratio_self j
  have hk := ratio_skew (a := a) (b := b) hν r h
    (Z := fun j => pair ν (3 * r j) (3 * r j) (2 * a + 1) (2 * b + 1) +
      pair ν (3 * r j) (3 * r j) (2 * b + 1) (2 * a + 1)) (j := j) ((hb _ _).add (hb _ _))
  have hq := ratio_add ν a b r h (Y := fun j => pair ν (3 * r j) (3 * r j) (2 * a + 1) (2 * b + 1))
    (Z := fun j => pair ν (3 * r j) (3 * r j) (2 * b + 1) (2 * a + 1)) (j := j) (hb _ _) (hb _ _)
  rw [hq] at hk
  have ho : (1 : ℝ) = _ := hs.symm.trans hk
  have h₃ := (abs_le.mp hj).2
  have h₄ := (abs_le.mp hj').2
  linarith

/-- The odd windows are detected as soon as the functional of every
extremal sequence has the listed properties. -/
theorem oddDetection_of_source (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hs : ∀ (a b : ℕ) (η : ℝ) (r h : ℕ → ℕ) (A : ℕ → ℝ), Extremal ν a b η r h A →
      ∃ g q : ℝ, Functional.Source (means ν z) (functional ν z a b r h) g q) :
    OddDetection ν := by
  by_contra hn
  obtain ⟨a, b, η, r, h, A, he⟩ := exists_extremal hn
  obtain ⟨g, q, hD⟩ := hs a b η r h A he
  obtain ⟨w, hw, hw', hne⟩ := he.nonzero hν hS hl ht
  exact hne (Functional.vanishes_of_limit hν hS hl hD hw hw')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
