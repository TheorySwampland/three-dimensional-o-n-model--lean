module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Cut
import Mathlib.Tactic.Linarith

/-! # Nuclear size of the cut-off of an average of products

At level `u` the cut-off of a product of two factors has nuclear size at
most `exp u` after any compression, and averages keep this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt

open MeasureTheory Set Matrix Real

variable {T X Y ι κ : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : X → ι} {r : Y → κ}

theorem step_total {φ : X → ℝ} (hφ : Measurable φ) :
    ∫⁻ z : ℝ × X, ENNReal.ofReal (step (φ z.2) z.1 ^ 2) ∂((volume.restrict (Ioi 0)).prod μ) ≤ 1 := by
  have hm : Measurable fun z : ℝ × X => step (φ z.2) z.1 :=
    measurable_step.comp ((hφ.comp measurable_snd).prodMk measurable_fst)
  rw [lintegral_prod_symm' _ (hm.pow_const 2).ennreal_ofReal]
  refine (lintegral_mono fun x => step_square (φ x)).trans ?_
  simp

theorem nuclear_layer (hq : Measurable q) (hr : Measurable r) {α : X → ℝ} {γ : Y → ℝ}
    (hα : Measurable α) (hγ : Measurable γ) :
    Nuclear (compress μ ν q r fun x y => ∫ s in Ioi (0:ℝ), step (α x) s * step (γ y) s) 1 := by
  have hf : Measurable fun z : ℝ × X => step (α z.2) z.1 :=
    measurable_step.comp ((hα.comp measurable_snd).prodMk measurable_fst)
  have hg : Measurable fun z : ℝ × Y => step (γ z.2) z.1 :=
    measurable_step.comp ((hγ.comp measurable_snd).prodMk measurable_fst)
  have h := nuclear_product (μ := μ) (ν := ν) (σ := volume.restrict (Ioi (0:ℝ))) hq hr hf hg
    (step_total hα) (step_total hγ)
  exact h

theorem nuclear_cut (hq : Measurable q) (hr : Measurable r) {α : X → ℝ} {β : Y → ℝ}
    (hα : Measurable α) (hβ : Measurable β) (ha : ∀ x, 0 ≤ α x) (hb : ∀ y, 0 ≤ β y) (u : ℝ) :
    Nuclear (compress μ ν q r fun x y => cut u (α x * β y)) (exp u) := by
  have hf : Measurable fun x => α x * exp (-u) := hα.mul_const (exp (-u))
  have hg : Measurable fun y => (β y)⁻¹ := hβ.inv
  have h := nuclear_layer (μ := μ) (ν := ν) hq hr hf hg
  have he (x : X) (y : Y) : cut u (α x * β y) =
      exp u * ∫ s in Ioi (0:ℝ), step (α x * exp (-u)) s * step (β y)⁻¹ s :=
    (cut_formula (ha x) (hb y)).symm
  simp only [he]
  rw [compress_smul]
  have h' := Nuclear.smul (s := exp u) h (exp_pos u).le
  rw [mul_one] at h'
  exact h'

theorem nuclear_cut_average (hq : Measurable q) (hr : Measurable r) {τ : Measure T}
    [IsProbabilityMeasure τ] {a : T → X → ℝ} {b : T → Y → ℝ} {L : ℝ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (ha' : ∀ t x, 0 ≤ a t x) (hb' : ∀ t y, 0 ≤ b t y) (hL : ∀ t x y, a t x * b t y ≤ L) (u : ℝ) :
    Nuclear (compress μ ν q r fun x y => ∫ t, cut u (a t x * b t y) ∂τ) (exp u) := by
  refine nuclear_average (L := L) ?_ (fun t x y => ?_) fun t =>
    nuclear_cut hq hr (ha.comp measurable_prodMk_left) (hb.comp measurable_prodMk_left)
      (ha' t) (hb' t) u
  · exact (measurable_cut u).comp
      ((ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
        (hb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  rw [abs_of_nonneg (cut_nonneg (mul_nonneg (ha' t x) (hb' t y)))]
  exact cut_le.trans (hL t x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Amplitude.Schmidt
end
