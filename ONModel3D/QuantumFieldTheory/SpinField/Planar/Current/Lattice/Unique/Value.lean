module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Neutral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Disjoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Bound

/-!
# Readings of a function of a region

A square-integrable function of an open region is read at every point at
distance larger than r from the region. The reading is linear, bounded and
continuous in the point.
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
open Stress.Shear.Net.Window (mass)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}
    {x : Point 2} {r : Spacing} {F G : Space μ} {U : Set (Point 2)}


/-- The reading, set to zero on functions which are not seen outside the ball. -/
@[expose] def value (K : Kernel 2) (hm : HasProducts μ) (Δ : ℝ) (v : Magnetic K Δ) (r : Spacing)
    (F : Space μ) (x : Point 2) : ℝ :=
  open Classical in if h : F ∈ outerSpace hm Δ x r then reading K hm Δ v x r ⟨F, h⟩ else 0

/-- The points at distance larger than r from a region. -/
@[expose] def clear (U : Set (Point 2)) (r : Spacing) : Set (Point 2) :=
  {x | ∀ y ∈ U, r.val < Critical.Interaction.radius (y - x)}

theorem value_eq (hm : HasProducts μ) (v : Magnetic K Δ) (h : F ∈ outerSpace hm Δ x r) :
    value K hm Δ v r F x = reading K hm Δ v x r ⟨F, h⟩ := dite_eq_left h

theorem value_add (hm : HasProducts μ) (v : Magnetic K Δ) (hF : F ∈ outerSpace hm Δ x r)
    (hG : G ∈ outerSpace hm Δ x r) :
    value K hm Δ v r (F + G) x = value K hm Δ v r F x + value K hm Δ v r G x := by
  rw [value_eq hm v hF, value_eq hm v hG, value_eq hm v (Submodule.add_mem _ hF hG),
    reading, reading, reading, ← mul_add, ← inner_add_right, ← map_add]
  rfl

theorem value_smul (hm : HasProducts μ) (v : Magnetic K Δ) (c : ℝ)
    (hF : F ∈ outerSpace hm Δ x r) :
    value K hm Δ v r (c • F) x = c * value K hm Δ v r F x := by
  rw [value_eq hm v hF, value_eq hm v (Submodule.smul_mem _ c hF), reading, reading,
    show (⟨c • F, Submodule.smul_mem _ c hF⟩ : outerSpace hm Δ x r) = c • ⟨F, hF⟩ from rfl,
    map_smul, real_inner_smul_right, mul_left_comm]

theorem value_sub (hm : HasProducts μ) (v : Magnetic K Δ) (hF : F ∈ outerSpace hm Δ x r)
    (hG : G ∈ outerSpace hm Δ x r) :
    value K hm Δ v r (F - G) x = value K hm Δ v r F x - value K hm Δ v r G x := by
  have h := value_add hm v (Submodule.sub_mem _ hF hG) hG
  rw [sub_add_cancel] at h
  linarith only [h]

theorem value_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) (v : Magnetic K Δ)
    (r : Spacing) (F : Space μ) (x : Point 2) :
    |value K hm Δ v r F x| ≤ (r.val ^ 2)⁻¹ * (‖v‖ * ‖F‖) := by
  by_cases hF : F ∈ outerSpace hm Δ x r
  · rw [value_eq hm v hF]
    exact reading_bound hν hS h hm v x r ⟨F, hF⟩
  · rw [value, dite_eq_right hF, abs_zero]
    positivity

theorem mem_outer (hm : HasProducts μ) (Δ : ℝ) (hF : F ∈ regionSpace hm U) (hx : x ∈ clear U r) :
    F ∈ outerSpace hm Δ x r := regionSpace_le_outer hm Δ x r hx hF

/-- The configurations with distinct points form an open set. -/
theorem free_open (n : ℕ) : IsOpen {p : Point 2 × Config 2 n | Free p.1 p.2} := by
  have h₁ : IsOpen {p : Point 2 × Config 2 n | Function.Injective p.2} :=
    (Stress.Fixed.Construction.isOpen_injective_config n).preimage continuous_snd
  have h₂ : IsOpen {p : Point 2 × Config 2 n | ∀ k, p.2 k ≠ p.1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_ne_fun ((continuous_apply k).comp continuous_snd) continuous_fst
  exact h₁.inter h₂

theorem free_of_support {a : Block} (ha : Within U a) (hd : Apart a) (hx : x ∈ clear U r)
    {y : Config 2 a.n} (hy : ∀ k, y k ∈ tsupport ⇑(a.f k)) : Free x y := by
  refine ⟨fun j k hjk => ?_, fun k hk => ?_⟩
  · by_contra hne
    exact Set.disjoint_left.mp (hd hne) (hy j) (hjk ▸ hy k)
  · have h := hx (y k) ((ha k).2 (hy k))
    rw [hk, sub_self, Stress.Geometry.interaction_radius] at h
    have h0 : radius (0 : Point 2) = 0 := by simp [radius]
    exact (h0 ▸ h).not_gt r.property

theorem mass_support {a : Block} {y : Config 2 a.n} (h : mass a.f y ≠ 0) (k : Fin a.n) :
    y k ∈ tsupport ⇑(a.f k) :=
  subset_tsupport _ (Finset.prod_ne_zero_iff.mp h k (Finset.mem_univ k))

theorem box_compact {a : Block} (ha : Within U a) :
    IsCompact {y : Config 2 a.n | ∀ k, y k ∈ tsupport ⇑(a.f k)} :=
  isCompact_pi_infinite fun k => (ha k).1.isCompact

/-- The integrand of a separated product is continuous in all variables. -/
theorem integrand_continuous {D : VectorKernel} {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v)
    (i : Fin 3) {a : Block} (ha : Within U a) (hd : Apart a) :
    ContinuousOn (fun p : Point 2 × Config 2 a.n => mass a.f p.2 * D i a.n a.l p.1 p.2)
      (clear U r ×ˢ Set.univ) := by
  have hc : Continuous fun p : Point 2 × Config 2 a.n => mass a.f p.2 := by
    unfold mass
    fun_prop
  rintro ⟨x, y⟩ ⟨hx, -⟩
  by_cases hy : ∀ k, y k ∈ tsupport ⇑(a.f k)
  · exact (hc.continuousAt.mul ((hD.continuous i a.n a.l).continuousAt
      ((free_open a.n).mem_nhds (free_of_support ha hd hx hy)))).continuousWithinAt
  · have hn : ∀ᶠ p : Point 2 × Config 2 a.n in 𝓝 (x, y), mass a.f p.2 * D i a.n a.l p.1 p.2 = 0 := by
      filter_upwards [continuous_snd.continuousAt.eventually
        ((box_compact ha).isClosed.isOpen_compl.mem_nhds hy)] with p hp
      rw [show mass a.f p.2 = 0 from by_contra fun h => hp (mass_support h), zero_mul]
    exact ((continuousAt_const (y := (0 : ℝ))).congr (hn.mono fun _ h => h.symm)).continuousWithinAt

/-- Every function of the region is read continuously. -/
theorem value_continuous (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hm : HasProducts μ) {D : VectorKernel}
    {v : Fin 3 → Magnetic K Δ} (hD : Neutral K Δ D v) (i : Fin 3) (hU : IsOpen U)
    (hF : F ∈ regionSpace hm U) : ContinuousOn (value K hm Δ (v i) r F) (clear U r) := by
  have hF' := hF
  rw [regionSpace_eq_apart hm h.moments hU] at hF'
  have hspan : ∀ G ∈ Submodule.span ℝ {P | ∃ a : Block, Within U a ∧ Apart a ∧ P = raw hm a},
      G ∈ regionSpace hm U ∧ ContinuousOn (value K hm Δ (v i) r G) (clear U r) := by
    intro G hG
    induction hG using Submodule.span_induction with
    | mem G hG =>
      obtain ⟨a, ha, hd, rfl⟩ := hG
      have hmem := raw_mem hm ha
      refine ⟨hmem, (continuousOn_integral_of_compact_support (μ := (volume : Measure (Config 2 a.n)))
        (box_compact ha) (f := fun x y => mass a.f y * D i a.n a.l x y) (integrand_continuous hD i ha hd)
        fun x y _ hy => ?_).congr fun x hx => ?_⟩
      · rw [show mass a.f y = 0 from by_contra fun hne => hy (mass_support hne), zero_mul]
      · rw [value_eq hm (v i) (mem_outer hm Δ hmem hx)]
        exact reading_apart hν hS h hm hD i (ha.mono fun y hy => hx y hy) hd _ rfl
    | zero =>
      refine ⟨Submodule.zero_mem _, (continuousOn_const (c := (0 : ℝ))).congr fun x hx => ?_⟩
      have := value_smul hm (v i) (0 : ℝ) (Submodule.zero_mem (outerSpace hm Δ x r))
      rwa [zero_smul, zero_mul] at this
    | add G H _ _ hG hH =>
      exact ⟨Submodule.add_mem _ hG.1 hH.1, (hG.2.add hH.2).congr fun x hx =>
        value_add hm (v i) (mem_outer hm Δ hG.1 hx) (mem_outer hm Δ hH.1 hx)⟩
    | smul c G _ hG =>
      exact ⟨Submodule.smul_mem _ c hG.1, (continuousOn_const.mul hG.2).congr fun x hx =>
        value_smul hm (v i) c (mem_outer hm Δ hG.1 hx)⟩
  obtain ⟨g, hg, hlim⟩ := mem_closure_iff_seq_limit.mp hF'
  have hC : 0 ≤ (r.val ^ 2)⁻¹ * ‖v i‖ := by positivity
  have hnorm : Tendsto (fun k => (r.val ^ 2)⁻¹ * ‖v i‖ * ‖F - g k‖) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := F)).sub hlim).norm.const_mul ((r.val ^ 2)⁻¹ * ‖v i‖)
    simpa only [sub_self, norm_zero, mul_zero] using this
  have hunif : TendstoUniformlyOn (fun k => value K hm Δ (v i) r (g k))
      (value K hm Δ (v i) r F) atTop (clear U r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [hnorm.eventually_lt_const hε] with k hk x hx
    have hgk := mem_outer hm Δ (hspan _ (hg k)).1 hx
    rw [Real.dist_eq, ← value_sub hm (v i) (mem_outer hm Δ hF hx) hgk]
    exact (value_bound hν hS h hm (v i) r _ x).trans_lt (by rwa [← mul_assoc])
  exact hunif.continuousOn (Frequently.of_forall fun k => (hspan _ (hg k)).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique
end
