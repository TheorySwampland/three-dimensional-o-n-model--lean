module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Bin

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Match

/-! A finite magnetic report between two angular tables. We use
the conditional total variation error for their full spin records.
The test on either table may vary with the mesh. -/

@[expose] public section
noncomputable section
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
  {I : Type*} {g : Sheet h l j t I} {x : Ω → I → ℝ}
  {L B H J R : ι → Set Site} {ρ : ι → Measure Spin}
  {W : ι → Reading}
open Stress.Fixed.Gap.Report (error extract)

def observeOn (A : Set Site) (σ : Spin) :=
  paste A (σ,Classical.choice (nonempty_of_isProbabilityMeasure vacuum))

theorem observeOn_measurable (A : Set Site) : Measurable (observeOn A) :=
  (paste_measurable A).comp (measurable_id.prodMk measurable_const)

def Screen (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (D H : ι → Set Site) : Prop :=
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  ∀ ε > (0:ℝ), ∃ (r : ℕ) (a : ι → Spin → Fin r), Bin h l j a ∧
    ∀ᶠ i in l, error vacuum (observeOn (D i)) (observeOn (H i)) (a i) < ε

theorem Screen.bounded (hs : Screen h l j D H) (hS : IsRawField S)
    (hm : ∀ i, Measurable (W i)) (hb : ∀ i σ, |W i σ| ≤ 1)
    (hd : ∀ᶠ i in l, DependsOn (W i) (D i)) (hw : WeakZero h l j W)
    {K : ℝ} (hk : 0 < K) (hv : ∀ᶠ i in l, Stress.Fixed.Gap.Report.Test (X i) K ∧ DependsOn (X i) (H i)) :
    Tendsto (fun i => ∫ σ, X i σ * W i σ ∂vacuum) l (𝓝 0) := by
  let : Nonempty Spin := nonempty_of_isProbabilityMeasure vacuum
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨r,a,ha,he⟩ := hs (ε/(8*K)) (by positivity)
  filter_upwards [hd,hv,he,hw.bin hS hm hb ha (show 0 < ε/(2*K) by positivity)]
    with i hi hx he hc
  have ht : Stress.Fixed.Gap.Report.Test (fun σ => X i σ / K) 1 := by
    refine ⟨hx.1.1.div_const _,fun σ => ?_⟩
    rw [abs_div,abs_of_pos hk]
    exact (div_le_one hk).mpr (hx.1.2 σ)
  obtain ⟨w,hh,hu⟩ := extract (μ := vacuum) (observeOn_measurable (D i))
    (observeOn_measurable (H i)) (ha.1 i) (show Stress.Fixed.Gap.Report.Test (W i) 1 from ⟨hm i,hb i⟩)
    (show Stress.Fixed.Gap.Report.Test (fun _ : Spin => K) K from ⟨measurable_const,fun _ => (abs_of_pos hk).le⟩)
    (fun _ => hk.le) ht
  have h₁ (σ) : W i (observeOn (D i) σ) = W i σ := paste_left _ hi _
  have h₂ (σ) : X i (observeOn (H i) σ) = X i σ := paste_left _ hx.2 _
  simp only [h₁,h₂,mul_div_cancel₀ _ hk.ne',one_mul] at hu
  simp_rw [mul_comm (W i _) K,mul_assoc K] at hu
  rw [integral_const_mul] at hu
  have hw' := (le_abs_self _).trans_lt (hc w hh.2)
  rw [Real.dist_eq,sub_zero]
  simp_rw [mul_comm (X i _)]
  refine hu.trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hw' hk)
    (mul_lt_mul_of_pos_left he (by positivity))).trans_eq ?_)
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
