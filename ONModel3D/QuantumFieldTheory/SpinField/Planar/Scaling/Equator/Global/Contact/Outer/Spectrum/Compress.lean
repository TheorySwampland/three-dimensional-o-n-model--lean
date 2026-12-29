module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Spectrum.Definition
import Mathlib.Tactic.Linarith

/-! # A fixed spectral threshold on a compressed amplitude

At product level twice the excess threshold, the weighted mass above
the level costs at most the mean excess divided by its threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum

open MeasureTheory Matrix Real Prior.Amplitude.Schmidt

variable {T X Y ι κ : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
  [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  {τ : Measure T} {μ : Measure X} {ν : Measure Y}
  [IsProbabilityMeasure τ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {q : X → ι} {r : Y → κ} {a : T → X → ℝ} {b : T → Y → ℝ} {L ε V : ℝ} {G : Matrix ι κ ℝ}

theorem compressed [DecidableEq ι] (hq : Measurable q) (hr : Measurable r)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (ha' : ∀ t x, 0 ≤ a t x) (hb' : ∀ t y, 0 ≤ b t y) (hL : ∀ t x y, a t x * b t y ≤ L)
    (h1 : ∫ x, ∫ y, mix τ a b x y ^ 2 ∂ν ∂μ = 1)
    (hε : 0 ≤ ε) (hV : 0 < V) {R : ℝ} (hR : 4*(2*V) ≤ R)
    (hd : ∀ i j, exp (-ε) * compress μ ν q r (mix τ a b) i j ≤ G i j ∧
      G i j ≤ exp ε * compress μ ν q r (mix τ a b) i j) :
    loss (G * Gᴴ) (posSemidef_self_mul_conjTranspose G) R ≤
      2*(exp ε - 1)^2 + 2*exp (-V) +
        (2/V) * ∫ x, ∫ y, ∫ t, mix τ a b x y * (a t x * b t y) *
          max 0 (log (a t x * b t y) - V) ∂τ ∂ν ∂μ := by
  let H : T × X × Y → ℝ := fun z => a z.1 z.2.1 * b z.1 z.2.2
  let ψ : X × Y → ℝ := fun z => mix τ a b z.1 z.2
  have hH : Measurable H := (ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (hb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h0 (z) : 0 ≤ H z := mul_nonneg (ha' _ _) (hb' _ _)
  have hHL (z) : H z ≤ L := hL _ _ _
  have hψ : Measurable ψ := hH.stronglyMeasurable.integral_prod_left'.measurable
  have hψb (z) : 0 ≤ ψ z ∧ ψ z ≤ L := average_bound (τ := τ) h0 hHL z
  have hψi : Integrable ψ (μ.prod ν) := integrable_bounded hψ fun z => by
    rw [abs_of_nonneg (hψb z).1]; exact (hψb z).2
  have hs : Integrable (fun z => ψ z ^ 2) (μ.prod ν) :=
    integrable_bounded (hψ.pow_const 2) fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hψb z).1 (hψb z).2 2
  have hK : ∑ i, ∑ j, compress μ ν q r (mix τ a b) i j ^ 2 ≤ 1 := by
    have h := sum_cell_sq_le (hq.prodMap hr) hψi hs
    rw [integral_prod _ hs,h1,Fintype.sum_prod_type] at h
    simpa only [compress_eq hψi] using h
  have hd' := distance_of_factor hε hK hd
  have hdist : pair (G - compress μ ν q r (mix τ a b)) (G - compress μ ν q r (mix τ a b)) ≤ (exp ε - 1)^2 := by
    simpa only [pair,Matrix.sub_apply,← sq] using hd'
  let w : T × X × Y → ℝ := fun z => ψ z.2
  have hw : Measurable w := hψ.comp measurable_snd
  have hw₀ (z) : 0 ≤ w z := (hψb z.2).1
  have hwL (z) : w z * H z ≤ L * L :=
    mul_le_mul (hψb z.2).2 (hHL z) (h0 z) ((h0 z).trans (hHL z))
  have hm (z) : 0 ≤ max 0 (log (H z) - V) ∧ max 0 (log (H z) - V) ≤ L :=
    ⟨le_max_left _ _,max_le ((h0 z).trans (hHL z))
      (by linarith only [log_le_self (h0 z),hHL z,hV])⟩
  have hi : Integrable (fun z => w z * H z * max 0 (log (H z) - V)) (τ.prod (μ.prod ν)) := by
    refine integrable_bounded (L := L*L*L)
      ((hw.mul hH).mul (measurable_const.max (hH.log.sub_const V))) fun z => ?_
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (hw₀ z) (h0 z)) (hm z).1)]
    exact mul_le_mul (hwL z) (hm z).2 (hm z).1 ((mul_nonneg (hw₀ z) (h0 z)).trans (hwL z))
  let J := ∫ z, w z * H z * max 0 (log (H z) - V) ∂(τ.prod (μ.prod ν))
  have hJ : J = ∫ x, ∫ y, ∫ t, mix τ a b x y * (a t x * b t y) *
      max 0 (log (a t x * b t y) - V) ∂τ ∂ν ∂μ :=
    (integral_prod_symm _ hi).trans (integral_prod _ hi.integral_prod_right)
  let u := 2 * V
  have hr' := loss_le (G := G) hR (nuclear_cut_average (τ := τ) (μ := μ) (ν := ν)
    hq hr ha hb ha' hb' hL u)
  have hcut : Measurable fun z => cut u (H z) := (measurable_cut u).comp hH
  have hbc := average_bound (τ := τ) (H := fun z => cut u (H z)) (fun z => cut_nonneg (h0 z))
    (fun z => cut_le.trans (hHL z))
  have hci : Integrable (fun z : X × Y => ∫ t, cut u (a t z.1 * b t z.2) ∂τ) (μ.prod ν) :=
    integrable_bounded hcut.stronglyMeasurable.integral_prod_left'.measurable fun z => by
      rw [abs_of_nonneg (hbc z).1]; exact (hbc z).2
  obtain ⟨hli,hle⟩ := Prior.Amplitude.Schmidt.loss_le (τ := τ) (ρ := μ.prod ν) hH h0 hHL u
  have hp := pair_compress_le (K := mix τ a b)
    (K' := fun x y => ∫ t, cut u (a t x * b t y) ∂τ) hq hr hψi hci hli
  have hq' := pair_close G (compress μ ν q r (mix τ a b))
    (compress μ ν q r fun x y => ∫ t, cut u (a t x * b t y) ∂τ)
  have hm' : V * excess (τ.prod (μ.prod ν)) w H u ≤ J := by
    have hi' : Integrable (fun z => w z * (if exp u < H z then H z else 0))
        (τ.prod (μ.prod ν)) := by
      refine integrable_bounded (hw.mul (Measurable.ite (measurableSet_lt measurable_const hH)
        hH measurable_const)) (fun z => excess_bound hw₀ h0 hwL u z)
    rw [excess, ← integral_const_mul]
    refine integral_mono (hi'.const_mul V) hi fun z => ?_
    dsimp only
    split_ifs with hz
    · rw [mul_comm V]
      exact mul_le_mul_of_nonneg_left
        ((show V ≤ log (H z) - V by
          have hlog := (lt_log_iff_exp_lt ((exp_pos _).trans hz)).mpr hz
          change 2 * V < _ at hlog
          linarith only [hlog]).trans (le_max_right _ _)) (mul_nonneg (hw₀ z) (h0 z))
    rw [mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (hw₀ z) (h0 z)) (le_max_left _ _)
  have hj : excess (τ.prod (μ.prod ν)) w H u ≤ J / V :=
    (le_div_iff₀ hV).2 ((mul_comm _ V).trans_le hm')
  have hle' := hp.trans (hle.trans hj)
  have he : exp (-u) ≤ exp (-V) := exp_le_exp.mpr (by dsimp [u]; linarith only [hV])
  rw [← hJ]
  rw [div_mul_eq_mul_div, mul_div_assoc]
  linarith only [hr',hq',hle',hdist,hj,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Spectrum
end
