module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeakImage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Quantize

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Finite

/-! A magnetic weak projection pairs correctly with every fixed
continuous magnetic test, by lifting a finite quantization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {w : I → Annulus t} {E F : Set (I → ℝ)}
  {A B : ι → Set Spin} {X : ι → Reading} {U : Ultrafilter ι}
  {y : (I → ℝ) → ℝ}

private theorem weighted_error {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v f : Ω → ℝ} (hu : Integrable u μ) (hv : Integrable v μ) (hf : Measurable f)
    (hb : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    |(∫ x, u x * f x ∂μ) - ∫ x, v x * f x ∂μ| ≤ ∫ x, |u x - v x| ∂μ := by
  have he : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1 :=
    .of_forall fun x => (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2
  have ha := hu.mul_bdd hf.aestronglyMeasurable he
  have hc := hv.mul_bdd hf.aestronglyMeasurable he
  rw [← integral_sub ha hc]
  refine abs_integral_le_integral_abs.trans
    (integral_mono (ha.sub hc).abs (hu.sub hv).abs fun x => ?_)
  change |u x * f x - v x * f x| ≤ |u x - v x|
  rw [← sub_mul,abs_mul,abs_of_nonneg (hb x).1]
  exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2

theorem WeakImage.simple {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {b : (I → ℝ) → α} {L : ι → Spin → α}
    (hy : WeakImage h l j w X y) (hx : ∀ i, Valid (X i))
    (ht : Table h l j w L b) (f : α → ℝ) :
    Tendsto (fun i => ∫ σ, f (L i σ) * X i σ ∂vacuum) l
      (𝓝 (∫ x, f (b x) * y x ∂record w Q)) := by
  have hl (k : α) : Lift h l j w {x | b x = k} (fun i => {σ | L i σ = k}) :=
    ⟨ht.measurable (measurableSet_singleton k),
      fun i => ht.observed i (measurableSet_singleton k),ht.mixed k⟩
  have he := tendsto_finsetSum Finset.univ fun k _ => (hy.2.2 _ _ (hl k)).const_mul (f k)
  simp_rw [← integral_const_mul] at he
  rw [by_level ht.measurable (fun k => hy.int.const_mul (f k))] at he
  exact he.congr fun i => by_level (ht.observed i)
    (fun k => ((hx i).int vacuum).const_mul (f k))

theorem WeakImage.score (hy : WeakImage h l j w X y) (hx : ∀ i, Valid (X i))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (G : Decision I) :
    Tendsto (fun i => ∫ σ, (G.pull w).lattice h (j i) σ * X i σ ∂vacuum) l
      (𝓝 (∫ x, G.read x * y x ∂record w Q)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨n,r,f,hr,hf,he⟩ := quantize (half_pos hd)
  let b := r ∘ G.read
  have hb : Measurable b := hr.comp G.measurable
  have hs : Supported h l j (fun _ => Set.univ) w :=
    fun k => .of_forall fun i _ _ hh => congrArg (fun σ => Window.normalized h (j i) σ (w k).val)
      (funext fun x => hh x trivial)
  obtain ⟨L,_,ht⟩ := (hs.access hS hb).table hb hν hS hj
  have hi : Integrable (f ∘ b) (record w Q) :=
    .of_bound ((measurable_of_countable f).comp hb).aestronglyMeasurable 1
      (.of_forall fun _ => (Real.norm_of_nonneg (hf _).1).trans_le (hf _).2)
  have hu : (∫ x, |f (b x) - G.read x| ∂record w Q) < ε/3 := by
    have hh := integral_mono (hi.sub (G.first _)).abs (integrable_const (ε/3/2))
      (fun x => (abs_sub_comm _ _).trans_le (he _ (G.bound x)).le)
    rw [integral_const,probReal_univ,one_smul] at hh
    exact hh.trans_lt (half_lt_self hd)
  have hv := (weighted_error hi (G.first _) hy.1 hy.2.1).trans_lt hu
  filter_upwards [(ht.distance hS hf G).eventually_lt_const hu,
    Metric.tendsto_nhds.mp (hy.simple hx ht f) _ hd] with i hu' hv'
  rw [Real.dist_eq] at hv' ⊢
  have hz : Valid (f ∘ L i) := ⟨(measurable_of_countable f).comp (ht.observed i),fun _ => hf _⟩
  have hw := (test_loss (hz.int vacuum) ((lattice_valid h hS (G.pull w) (j i)).int vacuum)
    (hx i)).trans_lt hu'
  rw [abs_sub_comm] at hw
  exact (abs_sub_le ..).trans_lt ((add_lt_add hw
    ((abs_sub_le ..).trans_lt (add_lt_add hv' hv))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
