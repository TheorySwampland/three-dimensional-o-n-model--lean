module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit.AxialWord

/-!
# Point splitting of the current in a joint limit

The splitting holds against all other insertions, uniformly on compact
sets of distinct points, with every position derivative, and uniformly
in the direction of the pair. A failure would give a sequence of widths,
directions and points. A diagonal choice of the spacing turns it into a
sequence of determinants of vanishing size, which replaces the bond.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress (position)
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Current.Lattice (SpinPairMeasurement)
open Current.Lattice.PointSplitting (displacement direction directed factor Replaces)
open Joint.Compact (Negligible insertion)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {P : Current.Mixed} {Δ C B : ℝ}
    {U : LocalTensor} {a : ℕ → Spacing} {G : Mixed} {n : ℕ}

/-- The lattice half-width of a pair with physical half-width h. -/
def half (b : Spacing) (h : ℝ) (v : Point 2) : Site := Scaling.Collision.cell b (h • v)

theorem position_twice (b : Spacing) (w : Site) :
    position b (w + w) = (2 : ℝ) • position b w := by
  funext i
  simp [position]
  ring

theorem insertion_axial (z : Spacing → Spacing) (U : LocalTensor) (b : Spacing) (v : Point 2) :
    insertion z U b (axial v) = (b.val⁻¹ ^ 2) • directed v := by
  funext σ
  have h := Current.Lattice.PointSplitting.current_origin z b v 0 σ
  have hσ : QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ :=
    funext fun u => congrArg σ (zero_add u)
  rw [hσ] at h
  exact h

/-- What is asked of the spacing at a given width and direction. -/
structure Fine (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (Δ B : ℝ) (a : ℕ → Spacing) (h : ℕ → ℝ) (v : ℕ → Point 2) (j k : ℕ) : Prop where
  ratio : dist (axialRatio ν z Δ B (h j) (a k) (half (a k) (h j) (v j) + half (a k) (h j) (v j)))
    1 < 1 / ((j : ℝ) + 1)
  direction : dist (direction (half (a k) (h j) (v j) + half (a k) (h j) (v j))) (v j) <
    1 / ((j : ℝ) + 1)
  long : (j : ℝ) ≤ radius (displacement (half (a k) (h j) (v j) + half (a k) (h j) (v j)))
  short : (a k).val * radius (displacement (half (a k) (h j) (v j) + half (a k) (h j) (v j))) <
    2 * h j + 1 / ((j : ℝ) + 1)

theorem fine_eventually (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B P)
    (ha : Vanishing a) {t : ℕ → ℝ} {v : ℕ → Point 2} (j : ℕ) (ht : 0 < t j)
    (hv : radius (v j) = 1) : ∀ᶠ k in atTop, Fine ν z Δ B a t v j k := by
  have hw := cell_tendsto ha (t j • v j)
  have hp : Tendsto (fun k => position (a k) (half (a k) (t j) (v j) + half (a k) (t j) (v j)))
      atTop (𝓝 ((2 * t j) • v j)) := by
    simp only [position_twice, mul_smul]
    exact hw.const_smul (2 : ℝ)
  have hu : radius ((2 * t j) • v j) = 2 * t j := by
    rw [Stress.Geometry.radius_smul (by positivity), hv, mul_one]
  have hu' : (2 * t j) • v j ≠ 0 := by
    intro he
    rw [he] at hu
    simp [radius] at hu
    exact ht.ne' hu
  have hd := direction_tendsto hu' hp
  rw [hu, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at hd
  have hl := length_tendsto hp
  rw [hu] at hl
  have he : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (axialRatio_tendsto hν hS h hB ha ht hu hp) _ he,
    Metric.tendsto_nhds.mp hd _ he, (length_atTop ha hu' hp).eventually_ge_atTop (j : ℝ),
    hl.eventually_lt_const (lt_add_of_pos_right _ he)] with k h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

/-- Along a fine choice of spacings the determinant replaces the bond. -/
theorem fine_negligible (hr : Replaces ν) (hb : BoundedPrediction) (ha : Vanishing a)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → Point 2} {v₀ : Point 2}
    (hv : Tendsto v atTop (𝓝 v₀)) {κ : ℕ → ℕ} (hκ : StrictMono κ)
    (hf : ∀ j, Fine ν z Δ B a t v j (κ j)) :
    Negligible (a ∘ κ) (fun j => (axialScale Δ B (t j) * (z (a (κ j))).val ^ 2) •
        area (half (a (κ j)) (t j) (v j) + half (a (κ j)) (t j) (v j)) -
          insertion z U (a (κ j)) (axial v₀)) ∧
      Tendsto (fun j => position (a (κ j)) (-half (a (κ j)) (t j) (v j))) atTop (𝓝 0) := by
  let ξ (j : ℕ) : Site := half (a (κ j)) (t j) (v j) + half (a (κ j)) (t j) (v j)
  have he := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hρ : Tendsto (fun j => axialRatio ν z Δ B (t j) (a (κ j)) (ξ j)) atTop (𝓝 1) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hf j).ratio.le) he)
  have hd : Tendsto (fun j => direction (ξ j)) atTop (𝓝 v₀) := by
    have h := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _)
        (fun j => (dist_eq_norm _ _).symm.trans_le (hf j).direction.le) he)
    have h' := h.add hv
    rw [zero_add] at h'
    exact h'.congr fun j => sub_add_cancel _ _
  have hs : Tendsto (fun j => (a (κ j)).val * radius (displacement (ξ j))) atTop (𝓝 0) := by
    have h := (ht.const_mul 2).add he
    rw [mul_zero, add_zero] at h
    exact squeeze_zero (fun j => mul_nonneg (a (κ j)).property.le (Real.sqrt_nonneg _))
      (fun j => (hf j).short.le) h
  constructor
  · have hn := area_negligible hr hb (ha.comp hκ.tendsto_atTop)
      (tendsto_atTop_mono (fun j => (hf j).long) tendsto_natCast_atTop_atTop) hs hd hρ
    refine Eq.mp (congrArg (Negligible (a ∘ κ)) (funext fun j => ?_)) hn
    have hf₀ : factor ν (ξ j) ≠ 0 := by
      intro h₀
      have h₁ := (hf j).ratio
      rw [axialRatio, h₀, div_zero, dist_zero_left, norm_one,
        lt_div_iff₀ (by positivity)] at h₁
      linarith only [h₁, Nat.cast_nonneg (α := ℝ) j]
    rw [insertion_axial]
    exact congrArg₂ (· - ·) (axialRatio_smul z Δ B (t j) (a (κ j)) hf₀) rfl
  · refine squeeze_zero_norm (fun j => ?_) hs
    have h₀ : 0 ≤ (a (κ j)).val := (a (κ j)).property.le
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg h₀ (Real.sqrt_nonneg _))).mpr fun i => ?_
    have hc := Current.Lattice.PointSplitting.coordinate_le (ξ j) i
    rw [Real.norm_eq_abs, position, abs_mul, abs_of_nonneg h₀]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hc) h₀
    simp only [ξ, Pi.neg_apply, Pi.add_apply]
    push_cast
    rw [abs_neg, ← two_mul, abs_mul, abs_two]
    linarith only [abs_nonneg ((half (a (κ j)) (t j) (v j) i : ℤ) : ℝ)]

/-- The splitting of a current along any sequence of widths, directions
and points. -/
theorem IsLimit.pair_tendsto (hG : IsLimit ν z U a G) (ha : Vanishing a)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hB : SpinPairMeasurement ν K Δ C B P)
    (hr : Replaces ν) (hb : BoundedPrediction) (hU : IsLocalTensor ν U) (hT : TameLabels z U)
    (l : Fin n → Label) (I : List (Fin (n + 1) × Fin 3)) {t : ℕ → ℝ} (h₀ : ∀ j, 0 < t j)
    (ht : Tendsto t atTop (𝓝 0)) {v : ℕ → Point 2} (h₁ : ∀ j, radius (v j) = 1) {v₀ : Point 2}
    (hv : Tendsto v atTop (𝓝 v₀)) {x : ℕ → Config 2 (n + 1)} {y : Config 2 (n + 1)}
    (hy : Function.Injective y) (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j => derivatives I (splitPair G Δ B (t j) (v j) l) (x j)) atTop
      (𝓝 (derivatives I (G (n + 1) (Fin.cons (axial v₀) l)) y)) := by
  have hu : Tendsto (fun j => -(t j • v j)) atTop (𝓝 0) := by
    have h := (ht.smul hv).neg
    rwa [zero_smul, neg_zero] at h
  have hne (j : ℕ) : -(t j • v j) ≠ 0 := by
    rw [neg_ne_zero, smul_ne_zero_iff]
    refine ⟨(h₀ j).ne', fun he => ?_⟩
    have h := h₁ j
    rw [he] at h
    simp [radius] at h
  simp only [← axialLegs_split]
  refine Legs.transfer (ι := Fin 2) hG ha hν hT hy hx (w := fun j k _ => -half (a k) (t j) (v j))
    (P := Fine ν z Δ B a t v) ?_ (fun j i => ?_)
    (fun j => fine_eventually hν hS h hB ha j (h₀ j) (h₁ j)) l
    (s := fun j k => -half (a k) (t j) (v j))
    (fun j k u => axialLegs_read hU z Δ B (t j) (v j) (a k) (half (a k) (t j) (v j)) l u)
    (fun κ hκ hf => fine_negligible hr hb ha ht hv hκ hf) I
  · exact (ends_eventually hy hx hu (.of_forall hne)).mono fun j hj _ => hj
  · refine (cell_tendsto ha (t j • v j)).neg.congr fun k => ?_
    exact (Stress.Fixed.Construction.position_neg_site _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Limit
end
