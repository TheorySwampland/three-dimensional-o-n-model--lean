module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.AtlasDensity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Global

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.WeightedScore

/-! An angular observable that is strongly magnetic can be paired
with the projection of a varying bounded test. Only fixed continuous
field tests enter the hypothesis about its continuum law. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {X Y : ι → Reading} {U : Ultrafilter ι}
  {Ω : Type*} [MeasurableSpace Ω] {M : ProbabilityMeasure Ω}
  {z : Ω → Field 2} {m : Ω → ℝ} {y : Field 2 → ℝ} {D : ι → Set Site}

def FixedJoint (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (X : ι → Reading) (M : ProbabilityMeasure Ω) (z : Ω → Field 2) (m : Ω → ℝ) : Prop :=
  ∀ G : Field 2 →ᵇ ℝ, (∀ ω, G ω ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun i => ∫ σ, X i σ * G (Window.normalized h (j i) σ) ∂vacuum)
      l (𝓝 (∫ ξ, m ξ * G (z ξ) ∂M.toMeasure))

theorem ProjectsField.integrable (hy : ProjectsField h l j Y y) :
    Integrable y Q.toMeasure :=
  .of_bound hy.1.aestronglyMeasurable 1 (.of_forall fun ω =>
    (Real.norm_of_nonneg (hy.2.1 ω).1).trans_le (hy.2.1 ω).2)

theorem FixedJoint.pair (hh : FixedJoint h l j X M z m)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (hs : Strong h l j t D X)
    (hv : ∀ i, Valid (Y i)) (hy : ProjectsField h l j Y y)
    (hm : Measurable m) (hb : ∀ ξ, m ξ ∈ Set.Icc (0:ℝ) 1)
    (hz : Measurable z) (hq : M.toMeasure.map z = Q.toMeasure) :
    Tendsto (fun i => ∫ σ, X i σ * Y i σ ∂vacuum) l
      (𝓝 (∫ ξ, m ξ * y (z ξ) ∂M.toMeasure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := ε/7
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨F,hf⟩ := hs _ hd
  obtain ⟨G,hg,he⟩ := field_density Q hy.1 hy.2.1 hd
  have hm₁ := (weighted_error hy.integrable (G.integrable Q.toMeasure)
    F.test.continuous.measurable (fun ω => F.bound _)).trans_lt he
  simp_rw [mul_comm _ (F.test _)] at hm₁
  have hi : Integrable (y ∘ z) M.toMeasure :=
    (integrable_map_measure hy.1.aestronglyMeasurable hz.aemeasurable).mp (hq ▸ hy.integrable)
  have hi' : Integrable (G ∘ z) M.toMeasure :=
    (integrable_map_measure G.continuous.aestronglyMeasurable hz.aemeasurable).mp (G.integrable _)
  have hm₂ := weighted_error hi hi' hm hb
  rw [← hq,integral_map hz.aemeasurable
    (hy.1.fun_sub G.continuous.measurable).abs.aestronglyMeasurable] at he
  have hr := hm₂.trans_lt he
  simp only [Function.comp_apply,mul_comm _ (m _)] at hr
  rw [abs_sub_comm] at hr
  filter_upwards [hf,Metric.tendsto_nhds.mp (hy.2.2 F.test) _ hd,
    Metric.tendsto_nhds.mp (whole_limit h hν hS hj (F.test * G)) _ hd,
    Metric.tendsto_nhds.mp (hh G hg) _ hd] with i hi h₁ h₂ h₃
  have hL := lattice_valid h hS F (j i)
  have hG : Valid (fun σ => G (Window.normalized h (j i) σ)) :=
    ⟨G.continuous.measurable.comp ((lattice_scaled hS (probeUnit ν S p)) _).1,fun _ => hg _⟩
  have h₀ := (test_loss ((hx i).int vacuum) (hL.int vacuum) (hv i)).trans_lt hi.2
  have h₄ := (test_loss ((hx i).int vacuum) (hL.int vacuum) hG).trans_lt hi.2
  rw [abs_sub_comm] at h₄
  rw [Real.dist_eq] at h₁ h₂ h₃ ⊢
  rw [abs_sub_comm] at h₂
  change |(∫ ω, F.test ω * G ω ∂Q.toMeasure) -
    ∫ σ, F.lattice h (j i) σ * G (Window.normalized h (j i) σ) ∂vacuum| < d at h₂
  have h₅ := (abs_sub_le ..).trans_lt (add_lt_add h₀ h₁)
  have h₆ := (abs_sub_le ..).trans_lt (add_lt_add hm₁ h₂)
  have h₇ := (abs_sub_le ..).trans_lt (add_lt_add h₄ h₃)
  exact (abs_sub_le ..).trans_lt ((add_lt_add h₅
    ((abs_sub_le ..).trans_lt (add_lt_add h₆
      ((abs_sub_le ..).trans_lt (add_lt_add h₇ hr))))).trans_eq (by unfold d; ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
