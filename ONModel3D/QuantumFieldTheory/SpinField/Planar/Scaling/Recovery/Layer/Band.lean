module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Reserve
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation by the observed terminal band

One reserve on the joint sample pays for all possible probe trees.
The resulting bound uses the full terminal record or any exterior
record obtained with a private channel. The constants are independent
of the number of preceding block steps.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band

open MeasureTheory ProbabilityTheory Filter
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Gap.Report (Test error variation_test)
open scoped ProbabilityTheory

variable {Λ Ω U V Y : Type} [MeasurableSpace Λ] [MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace Y]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
    {m n : ℕ} {ε C : ℝ}

theorem error_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → U) (z : Ω → V)
    (hR : Measurable R) : error μ x z R ≤ 1 := by
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  have ht := (variation_test (condDistrib (fun a => (x a,z a)) R μ)
    (condDistrib x R μ ×ₖ condDistrib z R μ)).mean (μ.map R)
  simp only [Kernel.prod_apply] at ht
  rw [error, integral_div]
  exact (div_le_iff₀ zero_lt_two).mpr (by rw [one_mul]; exact (le_abs_self _).trans ht)

namespace Realization

variable (T : Realization Λ μ x z R m n ε)

theorem marginals (hx : Measurable x) (hz : Measurable z) (hR : Measurable R) :
    ∀ᵐ y ∂μ.map R, condDistrib x R μ y = T.left y ∘ₘ T.posterior y ∧
      condDistrib z R μ y = T.right y ∘ₘ T.posterior y := by
  have hp := (hx.prodMk hz).aemeasurable (μ := μ)
  filter_upwards [T.joint, condDistrib_comp hR.aemeasurable hp measurable_fst,
    condDistrib_comp hR.aemeasurable hp measurable_snd] with y he hl hr
  let := T.left_markov y
  let := T.right_markov y
  rw [Kernel.map_apply _ measurable_fst,he,Measure.map_comp _ _ measurable_fst,
    ← Kernel.fst_eq,Kernel.fst_prod] at hl
  rw [Kernel.map_apply _ measurable_snd,he,Measure.map_comp _ _ measurable_snd,
    ← Kernel.snd_eq,Kernel.snd_prod] at hr
  exact ⟨hl,hr⟩

theorem average (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (h : m+16 ≤ n) {W : Y × Λ → ℝ}
    (hw : Probe.Reserve (μ.map R ⊗ₘ T.posterior) T.score (rim n) (depth m n) C W) :
    let k := depth m n
    let s : ℝ := (rim n).card
    error μ x z R ≤ Real.exp (-(Probe.decay*k)) *
      (s * Real.exp Probe.charge + 2 * (s * (C * Real.exp (Probe.decay/2*k)))) := by
  intro k s
  let := T.markov
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  obtain ⟨d,hd⟩ := hw.bounded
  let a (y : Y) := ∫ σ, W (y,σ) ∂T.posterior y
  have ha : Test a d :=
    ⟨(hd.1.stronglyMeasurable.integral_kernel_prod_right' (κ := T.posterior)).measurable,
      fun y => (hd.comp measurable_prodMk_left).mean _⟩
  have hi := ha.integrable (μ.map R)
  have hm : (∫ y, a y ∂μ.map R) ≤ s * (C * Real.exp (Probe.decay/2*k)) :=
    (Measure.integral_compProd (hd.integrable _)).symm.trans_le hw.mean
  let b (y : Y) := tvDist (condDistrib (fun σ => (x σ,z σ)) R μ y)
    ((condDistrib x R μ y).prod (condDistrib z R μ y))
  have hb : Test b 2 := by
    simpa only [b, Kernel.prod_apply] using variation_test
      (condDistrib (fun σ => (x σ,z σ)) R μ) (condDistrib x R μ ×ₖ condDistrib z R μ)
  have hs : ∀ᵐ y ∂μ.map R, b y ≤
      2 * Real.exp (-(Probe.decay*k)) * (s * Real.exp Probe.charge + 2 * a y) := by
    filter_upwards [T.joint, T.marginals hx hz hR, T.endpoints] with y hj he hu
    let := T.left_markov y
    let := T.right_markov y
    unfold b
    rw [hj,he.1,he.2]
    exact hu.restrict.variation (guard h) (hd.comp measurable_prodMk_left)
      (fun σ => hw.nonneg (y,σ)) (fun o ho S hS hr σ => hw.pays o ho S hS hr (y,σ))
  have hh := integral_mono_ae (hb.integrable (μ.map R))
    (((integrable_const _).add (hi.const_mul 2)).const_mul _) hs
  rw [integral_const_mul, integral_add' (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul] at hh
  rw [error, integral_div]
  refine (div_le_iff₀ zero_lt_two).mpr (hh.trans ?_)
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hm zero_le_two)) (by positivity : 0 ≤ 2 * Real.exp (-(Probe.decay*k)))).trans_eq ?_
  ring

end Realization

theorem estimate (hε : 0 < ε) (hC : 0 < C) (hc : Probe.Uniform ε C)
    (hx : Measurable x) (hz : Measurable z) (hR : Measurable R)
    (h : Data μ x z R m n ε) :
    error μ x z R ≤ prefactor C * (1+(n:ℝ))^2 * Real.exp (-(rate * ((n:ℝ)-m))) := by
  rcases lt_or_ge n (m+16) with hs | hl
  · exact (error_le_one μ x z hR).trans (short hC hs)
  obtain ⟨Λ,inst,⟨T⟩⟩ := h hl
  let := T.markov
  have : IsProbabilityMeasure (μ.map R) :=
    (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).mpr inferInstance
  obtain ⟨W,hw⟩ := hc (T.samples hε) (rim n) (depth m n)
  exact (T.average hx hz hR hl hw).trans (long hC hl)

/-- Uniform terminal separation from the product bound on the
local posterior errors. The normalization is half the variation norm. -/
theorem separation :
    ∃ ε C c : ℝ, 0 < ε ∧ 0 < C ∧ 0 < c ∧
    ∀ {Ω U V Y : Type} [MeasurableSpace Ω] [MeasurableSpace U] [MeasurableSpace V]
      [MeasurableSpace Y] [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → U} {z : Ω → V} {R : Ω → Y}
      {m n : ℕ}, m ≤ n → Measurable x → Measurable z → Measurable R → Data μ x z R m n ε →
      error μ x z R ≤ C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))) := by
  obtain ⟨ε,C,hε,hC,hc⟩ := Probe.uniform
  refine ⟨ε,prefactor C,rate,hε,prefactor_pos hC,rate_pos,?_⟩
  intro Ω U V Y _ _ _ _ _ _ _ _ μ _ x z R m n _ hx hz hR h
  exact estimate hε hC hc hx hz hR h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band
end
