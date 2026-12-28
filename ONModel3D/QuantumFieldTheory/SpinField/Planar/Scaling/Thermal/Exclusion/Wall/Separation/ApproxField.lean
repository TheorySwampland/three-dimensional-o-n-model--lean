module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Paired

/-! Strong realization by arbitrary fixed field scores, in a form
that can use an exterior region disjoint from the annulus. -/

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

def RealizesField (h : Realizes ν S p u Q) (l : Filter ι) (j : ι → ℕ)
    (X : ι → Reading) (y : Field 2 → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∃ G : Field 2 →ᵇ ℝ, (∀ ω, G ω ∈ Set.Icc (0:ℝ) 1) ∧
    (∫ ω, |G ω - y ω| ∂Q.toMeasure) < ε ∧
    ∀ᶠ i in l, loss vacuum (X i) (fun σ => G (Window.normalized h (j i) σ)) < ε

private theorem score_loss {A : Type*} [MeasurableSpace A] {μ : Measure A}
    {F X Y : A → ℝ} {c : ℝ} (hx : Integrable X μ) (hy : Integrable Y μ)
    (hf : Measurable F) (hb : ∀ ω, ‖F ω‖ ≤ c) :
    |(∫ ω, F ω * X ω ∂μ) - ∫ ω, F ω * Y ω ∂μ| ≤ c * (∫ ω, |X ω - Y ω| ∂μ) := by
  have ha := hx.mul_bdd hf.aestronglyMeasurable (c := c) (.of_forall hb)
  have hd := hy.mul_bdd hf.aestronglyMeasurable (c := c) (.of_forall hb)
  simp_rw [mul_comm (F _)]
  rw [← integral_sub ha hd,← integral_const_mul]
  refine abs_integral_le_integral_abs.trans (integral_mono (ha.sub hd).abs
    ((hx.sub hy).abs.const_mul _) fun ω => ?_)
  change |X ω * F ω - Y ω * F ω| ≤ c * |X ω - Y ω|
  rw [← sub_mul,abs_mul,mul_comm c]
  exact mul_le_mul_of_nonneg_left (hb ω) (abs_nonneg _)

theorem RealizesField.weak (ha : RealizesField h l j X y)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hj : Tendsto j l atTop)
    (hx : ∀ i, Valid (X i)) (hy : Measurable y) (hb : ∀ ω, y ω ∈ Set.Icc (0:ℝ) 1) :
    ProjectsField h l j X y := by
  refine ⟨hy,hb,fun F => Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  let c := ‖F‖+1
  have hc : 0 < c := by unfold c; positivity
  have hd : 0 < ε/3 := by positivity
  have hf (ω) : ‖F ω‖ ≤ c := (F.norm_coe_le_norm ω).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨G,hG,h₁,h₂⟩ := ha _ (div_pos hd hc)
  have hi : Integrable y Q.toMeasure := .of_bound hy.aestronglyMeasurable 1
    (.of_forall fun ω => (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2)
  have he := (score_loss (G.integrable _) hi F.continuous.measurable hf).trans_lt
    ((lt_div_iff₀' hc).mp h₁)
  filter_upwards [h₂,Metric.tendsto_nhds.mp (whole_limit h hν hS hj (F * G)) _ hd]
    with i hi' ht
  have hm : Measurable (Window.normalized h (j i)) :=
    ((lattice_scaled hS (probeUnit ν S p)) _).1
  have hv : Valid (fun σ => G (Window.normalized h (j i) σ)) :=
    ⟨G.continuous.measurable.comp hm,fun _ => hG _⟩
  have hu := (score_loss ((hx i).int vacuum) (hv.int vacuum)
    (F.continuous.measurable.comp hm) (fun σ => hf (Window.normalized h (j i) σ))).trans_lt
      ((lt_div_iff₀' hc).mp hi')
  rw [Real.dist_eq] at ht ⊢
  exact (abs_sub_le ..).trans_lt ((add_lt_add hu
    ((abs_sub_le ..).trans_lt (add_lt_add ht he))).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
