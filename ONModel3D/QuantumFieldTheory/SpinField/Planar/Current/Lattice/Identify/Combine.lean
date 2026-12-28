module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Zoom

/-!
# Finite combinations of magnetic windows as tests above the plane

The windows lie above the plane and are moved away by the inverse of a
small length. Their bound by functions of the reference cube is the norm
of the radial vector after the flow by this length.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Stress.Geometry
open Stress (magneticExtension magneticExtension_conformal magneticExtension_spin)
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Insertion.Radial (flow boundedOrbit)
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Window (raw radial Exterior contraction contraction_norm contraction_inner
  interior_of_valid)
open Stress.Multiple.Expansion.Window (Block placeTest placeTest_comp placeTest_compact
  placeTest_support width)
open QFTInfra.Field.CorrelationFunction
open scoped Topology RealInnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {ρ s : Spacing}
    {ι : Type} {I : Finset ι} {c : ι → ℝ} {a : ι → Block}

/-- A finite combination of products of windows. -/
def combine (I : Finset ι) (c : ι → ℝ) (a : ι → Block) (ω : Field 2) : ℝ :=
  ∑ j ∈ I, c j * (a j).value ω

theorem value_continuous (b : Block) : Continuous b.value :=
  continuous_finsetProd _ fun i _ => continuous_eval_const (b.tests i)

theorem combine_continuous (I : Finset ι) (c : ι → ℝ) (a : ι → Block) :
    Continuous (combine I c a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (value_continuous (a j))

theorem value_sampled (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing) {g : Block}
    (hg : g.compact) : Continuous fun σ => g.value (sampled z S b σ) :=
  continuous_finsetProd _ fun i _ => sampled_continuous hS z b (g.l i) (hg i)

theorem value_square (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ) (g : Block) :
    ∃ B : ℝ, ∀ᶠ b : Spacing in atBot, (∫ σ, g.value (sampled z S b σ) ^ 2 ∂ν.toMeasure) ≤ B := by
  refine ⟨mixedMoment μ (g.join g).tests + 1, ?_⟩
  filter_upwards [(hl.2 (g.n + g.n) (g.join g).tests).2.2.eventually_le_const (lt_add_one _)]
    with b h
  refine le_trans (le_of_eq ?_) h
  refine Eq.trans ?_ (law_integral hS z b (value_continuous (g.join g)).measurable).symm
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [sq]
  exact (Block.value_join g g _).symm

theorem combine_upper (hS : IsRawField S) (hl : HasFieldLimit atBot (law ν S z) μ)
    (hu : ∀ j ∈ I, ∀ i, Above ((a j).f i)) : Upper ν S z (combine I c a) := by
  have hv (b : Spacing) (j) (hj : j ∈ I) : Continuous fun σ => (a j).value (sampled z S b σ) :=
    value_sampled hS z b fun i => (hu j hj i).1
  have hc (b : Spacing) : Continuous (combine I c a ∘ sampled z S b) :=
    continuous_finsetSum _ fun j hj => continuous_const.mul (hv b j hj)
  refine ⟨combine_continuous I c a, fun b => .of_continuous (hc b), fun b => ?_, ?_⟩
  · refine ⟨⋃ j ∈ I, ⋃ i, location b ⁻¹' tsupport ⇑((a j).f i), ?_, ?_, ?_⟩
    · exact I.finite_toSet.biUnion fun j hj =>
        Set.finite_iUnion fun i => location_finite (hu j hj i).1 b
    · intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hj, i, hx⟩ := hx
      have h₀ : 0 < b.val * (x 0 : ℝ) := (hu j hj i).2 _ hx
      have h₁ : (0 : ℝ) < x 0 := pos_of_mul_pos_right h₀ (le_of_lt b.property)
      have h₂ : 0 < x 0 := by exact_mod_cast h₁
      change 0 ≤ 2 * x 0
      omega
    · intro σ τ h
      refine Finset.sum_congr rfl fun j hj => congrArg (c j * ·) (Finset.prod_congr rfl fun i _ => ?_)
      exact sampled_above hS z b ((a j).l i) (hu j hj i).1 fun x hx =>
        h x (Set.mem_biUnion hj (Set.mem_iUnion_of_mem i hx))
  · choose B hB using fun j => value_square (ν := ν) (z := z) hS hl (a j)
    refine ⟨I.card * ∑ j ∈ I, c j ^ 2 * B j, ?_⟩
    filter_upwards [(eventually_all_finset I).mpr fun j _ => hB j] with b h
    have hi (j) (hj : j ∈ I) : Integrable (fun σ => c j ^ 2 * (a j).value (sampled z S b σ) ^ 2)
        ν.toMeasure :=
      (continuous_const.mul ((hv b j hj).pow 2)).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hm := integral_mono (((hc b).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
      (μ := ν.toMeasure)) ((integrable_finsetSum I hi).const_mul (I.card : ℝ)) fun σ => by
        have h₁ := sq_sum_le_card_mul_sum_sq (s := I)
          (f := fun j => c j * (a j).value (sampled z S b σ))
        simp only [mul_pow] at h₁
        exact h₁
    refine hm.trans ?_
    rw [integral_const_mul, integral_finsetSum _ hi]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_) (Nat.cast_nonneg _)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h j hj) (sq_nonneg _)

/-- The bound of the moved windows by functions of the reference cube. -/
theorem combine_reads (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : ∀ j, Exterior (a j)) {r : Spacing}
    (hr : r.val = 7 / 4 * ρ.val) (hr₁ : r.val ≤ 1) (hs : s.val = ρ.val⁻¹) :
    Reads μ (combine I c fun j => (a j).place Δ s cubeCenter)
      ‖flow (magneticExtension K) Δ r.val
        (∑ j ∈ I, c j • radial K Δ ((a j).invert Δ))‖ := by
  intro b j g hb A hA hq
  have hc := magneticExtension_conformal hν hS h
  have ho := boundedOrbit hν hS h (fun n l x _ => congrFun (magneticExtension_spin K n l) x) hc
  have hρ : 0 < ρ.val := ρ.property
  let F : (Fin j → ℝ) → ℝ := fun v => g fun i => decide (v i < (b i.val).level)
  have hF : Measurable F := by
    refine (measurable_of_finite g).comp (Measurable.of_eval fun i => measurable_to_bool ?_)
    have hs := measurableSet_lt (measurable_pi_apply (X := fun _ : Fin j => ℝ) i)
      (measurable_const (a := (b i.val).level))
    convert hs using 1
    ext v
    simp
  have hm : Measurable fun ω : Field 2 => F fun i => ω (b i.val).test :=
    (measurable_of_finite g).comp (marks_field b j)
  have hP : MemLp (fun ω : Field 2 => F fun i => ω (b i.val).test) 2 μ.toMeasure :=
    MemLp.of_bound hm.aestronglyMeasurable (∑ s, |g s|) (.of_forall fun ω =>
      Finset.single_le_sum (f := fun s => |g s|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
  have hreg := Stress.Shear.Net.Window.regular hν hS h
  have hp := hreg.products
  have hmem : hP.toLp _ ∈ localSpace μ cubeCenter cubeRadius.val :=
    Stress.Shear.Net.Law.local_mem (f := fun i : Fin j => (b i.val).test) hreg
      (fun i => ⟨(hb i.val).1, fun y hy => cube_ball ((hb i.val).2 hy)⟩) hF hP
  let Q : localSpace μ cubeCenter cubeRadius.val := ⟨hP.toLp _, hmem⟩
  let V := contraction hν hS h hp cubeCenter cubeRadius Q
  let t : Spacing := ⟨r.val⁻¹, inv_pos.mpr r.property⟩
  have hw : width cubeRadius t = s := by
    refine Subtype.ext ?_
    change 7 / 4 * r.val⁻¹ = s.val
    rw [hs, hr]
    field_simp
  have hplace (d : Block) : (d.place Δ t 0).place Δ cubeRadius cubeCenter =
      d.place Δ s cubeCenter := by
    have he : placeTest Δ cubeRadius cubeCenter ∘ placeTest Δ t 0 = ⇑(placeTest Δ s cubeCenter) := by
      funext f
      have h₁ := placeTest_comp Δ cubeRadius t 0 cubeCenter f
      rwa [smul_zero, zero_add, hw] at h₁
    simp only [Block.place, Block.map, ← Function.comp_assoc, he]
  have hterm (k : ι) : (∫ ω : Field 2, (F fun i => ω (b i.val).test) *
      ((a k).place Δ s cubeCenter).value ω ∂μ.toMeasure) =
      ⟪V, flow (magneticExtension K) Δ r.val (radial K Δ ((a k).invert Δ))⟫ := by
    have ht₁ : 1 ≤ t.val := (one_le_inv₀ r.property).mpr hr₁
    have he := exterior_place (ha k) Δ ht₁
    have h₁ := contraction_inner hν hS h hp cubeCenter cubeRadius Q (interior_of_valid (he.valid Δ))
    rw [Block.invert_twice he.good Δ, hplace, radial_place hc ho (ha k) hr₁ rfl] at h₁
    refine Eq.trans ?_ h₁
    rw [real_inner_comm]
    refine Eq.trans ?_ (Stress.Shear.Net.Law.inner_toLp _ hP).symm
    refine integral_congr_ae ?_
    filter_upwards [Stress.Shear.Net.Law.product_ae hp ((a k).place Δ s cubeCenter).tests] with ω hω
    rw [mul_comm]
    exact congrArg (· * _) hω.symm
  have hint (k : ι) : Integrable (fun ω : Field 2 => (F fun i => ω (b i.val).test) *
      (c k * ((a k).place Δ s cubeCenter).value ω)) μ.toMeasure := by
    have h₁ := (hP.integrable_mul (Stress.Shear.Net.Law.memLp_product hp
      ((a k).place Δ s cubeCenter).tests)).const_mul (c k)
    refine h₁.congr (.of_forall fun ω => ?_)
    exact mul_left_comm _ _ _
  have hsum : (∫ ω : Field 2, g (marks b j ω) *
      combine I c (fun j => (a j).place Δ s cubeCenter) ω ∂μ.toMeasure) =
      ⟪V, flow (magneticExtension K) Δ r.val (∑ j ∈ I, c j • radial K Δ ((a j).invert Δ))⟫ := by
    change (∫ ω : Field 2, (F fun i => ω (b i.val).test) *
      ∑ k ∈ I, c k * ((a k).place Δ s cubeCenter).value ω ∂μ.toMeasure) = _
    simp only [Finset.mul_sum]
    rw [integral_finsetSum _ fun k _ => hint k, map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, real_inner_smul_right, ← hterm, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun ω => mul_left_comm _ _ _)
  have hn : ‖Q‖ ≤ A := by
    change ‖hP.toLp _‖ ≤ A
    refine le_of_sq_le_sq ?_ hA
    rw [← real_inner_self_eq_norm_sq, Stress.Shear.Net.Law.inner_toLp]
    refine le_trans (le_of_eq (integral_congr_ae ?_)) hq
    filter_upwards [hP.coeFn_toLp] with ω hω
    rw [hω, sq]
    rfl
  rw [hsum]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((contraction_norm hν hS h hp cubeCenter cubeRadius Q).trans hn) (norm_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
