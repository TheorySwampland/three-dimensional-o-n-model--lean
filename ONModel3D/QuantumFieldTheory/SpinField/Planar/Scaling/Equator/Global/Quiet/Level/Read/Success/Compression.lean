module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Success.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Schmidt.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The averaged positive kernel bounds an integrated rank tail
of the reference matrix. The compression error is quadratic, times
the logarithm of the number of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success

open MeasureTheory Real
open Equator.Prior.Amplitude.Schmidt

variable {T X Y ι κ : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] [DecidableEq ι]
    [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    {τ : Measure T} {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure τ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {q : X → ι} {r : Y → κ} {a : T → X → ℝ} {b : T → Y → ℝ} {L ε V : ℝ} {G : Matrix ι κ ℝ}

theorem compression (hq : Measurable q) (hr : Measurable r)
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    (ha' : ∀ t x, 0 ≤ a t x) (hb' : ∀ t y, 0 ≤ b t y) (hL : ∀ t x y, a t x * b t y ≤ L)
    (h1 : ∫ x, ∫ y, mix τ a b x y ^ 2 ∂ν ∂μ = 1)
    (hG : ∑ i, ∑ j, G i j ^ 2 = 1) (hε : 0 ≤ ε) (hV : 0 ≤ V)
    (hd : ∀ i j, exp (-ε) * compress μ ν q r (mix τ a b) i j ≤ G i j ∧
      G i j ≤ exp ε * compress μ ν q r (mix τ a b) i j) :
    Reserve (list G) V (16 * exp (-V) + 4 * (exp ε - 1)^2 * log (Fintype.card ι) +
      16 * ∫ x, ∫ y, ∫ t, mix τ a b x y * (a t x * b t y) *
        max 0 (log (a t x * b t y) - V) ∂τ ∂ν ∂μ) := by
  let H : T × X × Y → ℝ := fun z => a z.1 z.2.1 * b z.1 z.2.2
  let ψ : X × Y → ℝ := fun z => mix τ a b z.1 z.2
  have hH : Measurable H := (ha.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
    (hb.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have h0 (z) : 0 ≤ H z := mul_nonneg (ha' _ _) (hb' _ _)
  have hHL (z) : H z ≤ L := hL _ _ _
  have hψ : Measurable ψ := hH.stronglyMeasurable.integral_prod_left'.measurable
  have hψb (z) : 0 ≤ ψ z ∧ ψ z ≤ L := average_bound (τ := τ) h0 hHL z
  have hψi : Integrable ψ (μ.prod ν) := integrable_bounded hψ fun z => by
    rw [abs_of_nonneg (hψb z).1]
    exact (hψb z).2
  let δ := exp ε - 1
  have hdist : pair (G - compress μ ν q r (mix τ a b)) (G - compress μ ν q r (mix τ a b)) ≤ δ^2 := by
    have hs : Integrable (fun z => ψ z ^ 2) (μ.prod ν) :=
      integrable_bounded (hψ.pow_const 2) fun z => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hψb z).1 (hψb z).2 2
    have hk : ∑ i, ∑ j, compress μ ν q r (mix τ a b) i j ^ 2 ≤ 1 := by
      have h := sum_cell_sq_le (hq.prodMap hr) hψi hs
      have h1' : ∫ z, ψ z^2 ∂(μ.prod ν) = 1 := (integral_prod _ hs).trans h1
      rw [h1',Fintype.sum_prod_type] at h
      simpa only [compress_eq hψi] using h
    simpa only [pair,Matrix.sub_apply,← sq] using distance_of_factor hε hk hd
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
  let U := max V (log (Fintype.card ι) / 4)
  have hU : V ≤ U := le_max_left _ _
  have hn : log (Fintype.card ι) ≤ 4*U := by
    linarith only [le_max_right V (log (Fintype.card ι) / 4)]
  let E := excess (τ.prod (μ.prod ν)) w H
  have hE : IntervalIntegrable E volume V U := excess_interval hw hH hw₀ h0 hwL hU
  have hx : IntervalIntegrable (fun u => exp (-u)) volume V U :=
    (continuous_exp.comp continuous_neg).intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => 2*δ^2) volume V U := intervalIntegrable_const
  refine ⟨U,fun u => 2*δ^2 + 2*E u + 2*exp (-u),hU,hn,
    (hc.add (hE.const_mul 2)).add (hx.const_mul 2),?_,?_⟩
  · intro u _
    refine (tail G (by simpa only [pair,← sq] using hG)
      (nuclear_cut_average (μ := μ) (ν := ν) (τ := τ) hq hr ha hb ha' hb' hL u)).trans ?_
    have hcut : Measurable fun z => cut u (H z) := (measurable_cut u).comp hH
    have hbc := average_bound (τ := τ) (H := fun z => cut u (H z)) (fun z => cut_nonneg (h0 z))
      (fun z => cut_le.trans (hHL z))
    have hci : Integrable (fun z : X × Y => ∫ t, cut u (a t z.1 * b t z.2) ∂τ) (μ.prod ν) :=
      integrable_bounded hcut.stronglyMeasurable.integral_prod_left'.measurable fun z => by
        rw [abs_of_nonneg (hbc z).1]; exact (hbc z).2
    obtain ⟨hli,hle⟩ := loss_le (τ := τ) (ρ := μ.prod ν) hH h0 hHL u
    have hp := pair_compress_le (K := mix τ a b)
      (K' := fun x y => ∫ t, cut u (a t x * b t y) ∂τ) hq hr hψi hci hli
    have hq' := pair_close G (compress μ ν q r (mix τ a b))
      (compress μ ν q r fun x y => ∫ t, cut u (a t x * b t y) ∂τ)
    have hle' := hp.trans hle
    change _ ≤ E u at hle'
    linarith only [hq',hle',hdist]
  have ht : ∫ u in V..U, E u ≤ J := excess_total hw hH hw₀ h0 hwL hU hi
  have hsum : (∫ u in V..U, 2*δ^2 + 2*E u + 2*exp (-u)) =
      (U-V) * (2*δ^2) + 2 * (∫ u in V..U, E u) + 2 * (exp (-V) - exp (-U)) := by
    rw [intervalIntegral.integral_add (hc.add (hE.const_mul 2)) (hx.const_mul 2),
      intervalIntegral.integral_add hc (hE.const_mul 2),intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,exp_total,smul_eq_mul]
  rw [hsum]
  have hN : 0 ≤ log (Fintype.card ι) := log_natCast_nonneg _
  have hUV : U - V ≤ log (Fintype.card ι) / 4 := by
    rw [sub_le_iff_le_add]
    exact max_le (by linarith only [hN]) (by linarith only [hV])
  have hUV' := mul_le_mul_of_nonneg_right hUV (show 0 ≤ 2*δ^2 by positivity)
  rw [← hJ]
  change _ ≤ 16 * exp (-V) + 4 * δ^2 * log (Fintype.card ι) + 16 * J
  linarith only [ht,hUV',(exp_pos (-U)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Success
end
