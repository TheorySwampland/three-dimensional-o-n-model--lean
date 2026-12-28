module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Sign

/-!
# Reflection and continuity of the functional

The functional is odd under the tangential mirror, with one more sign for
each bond orthogonal to it. It is continuous in the positions of the
letters.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Functional (Word normalSign)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem hyper_top : (hyperfilter ℕ : Filter ℕ) ≤ atTop := fun _ hs => hyper_le hs

/-- Products of translated letters are letters at sites. -/
theorem letters_family (z : Spacing → Spacing) (r : ℕ → ℕ) (l : Fin m → Base)
    (x : ℕ → Fin m → Site) : (fun j => ∏ i, shift (x j i) (slot z (r j) (l i))) =
      fun j => letters z (r j) l (x j) := funext fun j => (letters_apply z (r j) l (x j)).symm

theorem real_position {n : ℕ} (hn : 0 < n) (x : Site) :
    position (mesh n) x = (n : ℝ)⁻¹ • real x := by
  funext k
  change (mesh n).val * (x k : ℝ) = (n : ℝ)⁻¹ * (x k : ℝ)
  rw [mesh_val hn]

/-- Sites within a bounded distance of the scaled points have the right positions. -/
theorem positions_tend (hr : Tendsto r atTop atTop) {y : Config 2 m} {x : ℕ → Fin m → Site}
    {B : ℝ} (hx : ∀ᶠ j in atTop, ∀ i, ‖real (x j i) - (r j : ℝ) • y i‖ ≤ B) :
    Tendsto (fun j => position (mesh (r j)) ∘ x j) atTop (𝓝 y) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun j => B / (r j : ℝ)) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hr).const_div_atTop B
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [hx, hr.eventually_gt_atTop 0] with j hj hj₀
  have hr₀ : (0 : ℝ) < r j := by exact_mod_cast hj₀
  have he : position (mesh (r j)) (x j i) - y i =
      (r j : ℝ)⁻¹ • (real (x j i) - (r j : ℝ) • y i) := by
    rw [real_position hj₀, smul_sub, inv_smul_smul₀ hr₀.ne']
  change ‖position (mesh (r j)) (x j i) - y i‖ ≤ _
  rw [he, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hj i) hr₀.le

theorem real_mirror (x : Site) : real (M x) = Functional.mirror (real x) := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [real, Functional.mirror]
  · simp [real, Functional.mirror, Displacement.Fold.M_apply, hk]

theorem mirror_linear (c : ℝ) (p q : Point 2) :
    Functional.mirror p - c • Functional.mirror q = Functional.mirror (p - c • q) := by
  funext k
  by_cases hk : k = 0
  · subst k
    simp [Functional.mirror]
    ring
  · simp [Functional.mirror, hk]

theorem flip_word {n : ℕ} (l : Fin n → Base) (y : Config 2 n) :
    Functional.flip (Functional.word l y) = Functional.word l fun i => Functional.mirror (y i) := by
  unfold Functional.flip Functional.word
  rw [Multiset.map_map]
  rfl

theorem sign_word {n : ℕ} (l : Fin n → Base) (y : Config 2 n) :
    normalSign (Functional.word l y) = ∏ i, planeSign (l i) := by
  unfold normalSign Functional.word
  rw [Multiset.map_map]
  rfl

/-- The pairing of a reflected reading changes sign. -/
theorem ratio_mirror (hν : IsFreeBoundaryState betaChi ν) {X : Observable}
    (hX : IsBoundedObservable X) (j : ℕ) :
    ratio ν a b r h (fun _ => fun σ => X (σ ∘ M)) j = -ratio ν a b r h (fun _ => X) j := by
  rw [ratio, ratio, ← neg_div]
  congr 1
  rw [← mirror_free hν (hX.mul (far_bounded ν a b (r j) (h j))).1, ← integral_neg]
  exact integral_congr_ae (.of_forall fun σ => by simp only [far_mirror, mul_neg, neg_neg])

/-- The field flip of the source. -/
theorem Extremal.flip (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) (w : Word) (hw : Functional.Separated w) :
    functional ν z a b r h (Functional.flip w) = -normalSign w * functional ν z a b r h w := by
  obtain ⟨n, l, y, rfl⟩ := exists_letters w
  have hy := (Functional.word_separated l y).mp hw
  have hy' : Function.Injective fun i => Functional.mirror (y i) :=
    Functional.mirror_injective.comp hy
  let u (j : ℕ) (i : Fin n) := cell (mesh (r j)) (y i)
  have hu : ∀ᶠ j in atTop, ∀ i, ‖real (u j i) - (r j : ℝ) • y i‖ ≤ 1 := by
    filter_upwards [he.radii.eventually_gt_atTop 0] with j hj i
    exact cell_close hj (y i)
  have hv : ∀ᶠ j in atTop, ∀ i,
      ‖real (M (u j i)) - (r j : ℝ) • Functional.mirror (y i)‖ ≤ 1 := by
    filter_upwards [hu] with j hj i
    rw [real_mirror, mirror_linear, Functional.mirror_norm]
    exact hj i
  have hm : Moves ν z a b r h := he.moves hν hS hl ht hp
  have h₁ := hm l y hy u ((positions_tend he.radii hu).mono_left hyper_top)
  have h₂ := hm l _ hy' (fun j i => M (u j i))
    ((positions_tend he.radii hv).mono_left hyper_top)
  rw [letters_family] at h₁ h₂
  rw [flip_word, sign_word]
  refine tendsto_nhds_unique h₂ ((h₁.const_mul (-∏ i, planeSign (l i))).congr fun j => ?_)
  have hs : (∏ i, planeSign (l i)) * ∏ i, planeSign (l i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => ?_
    unfold planeSign
    split <;> norm_num
  have hb := letters_bounded z (r j) l (u j)
  have hmr := ratio_mirror (a := a) (b := b) (r := r) (h := h) hν hb j
  have hform : (fun σ => letters z (r j) l (u j) (σ ∘ M)) =
      (∏ i, planeSign (l i)) • letters z (r j) l fun i => M (u j i) :=
    funext fun σ => letters_mirror z (r j) l (u j) σ
  rw [hform] at hmr
  have hsm := ratio_smul ν a b r h (fun _ => ∏ i, planeSign (l i))
    (fun j => letters z (r j) l fun i => M (u j i)) j
  change ratio ν a b r h (fun _ => (∏ i, planeSign (l i)) • letters z (r j) l fun i => M (u j i)) j =
    _ * ratio ν a b r h (fun _ => letters z (r j) l fun i => M (u j i)) j at hsm
  rw [hsm] at hmr
  change -(∏ i, planeSign (l i)) * ratio ν a b r h (fun _ => letters z (r j) l (u j)) j =
    ratio ν a b r h (fun _ => letters z (r j) l fun i => M (u j i)) j
  linear_combination (-(∏ i, planeSign (l i))) * hmr +
    ratio ν a b r h (fun _ => letters z (r j) l fun i => M (u j i)) j * hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
