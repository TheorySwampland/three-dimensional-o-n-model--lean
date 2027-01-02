module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Compare

/-! On every nonempty support the discrepancy between the two readings loses one order beyond the explicit support power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

open Network Network.Flow MeasureTheory
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation (Record grade)
open Shield.Frontier.Letter.Activation.Record (Reading divided continuation charge)
open Scaling.Selection.Letter.Period.Magnetic (N)
open UniqueCFT.Report (Law)
open Shield.Frontier.Letter.Pairing (exponent)
open Real (exp)

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    {D : Record F W η θ B X} {T : Reading W} {δ : ℝ}
    {Ω I Z : Type} [MeasurableSpace Ω] [Fintype I] [Fintype Z] [DecidableEq I]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Q : Ω → I → Law Z}
    {q : Law (I → Z)} {c : ℝ} {g : (I → Z) → ℝ}
    {u : ℝ → ℕ → N W}

variable {l : Filter ℝ} {f : ℂ → ℂ}
theorem occupied (hℓ : l ≤ 𝓝[≠] 0)
    (hd : D.Decoupled T c μ Q g) (hq : Base μ Q q δ)
    (hg : ∀ i, g i ∈ Set.Icc 0 1)
    (hs : 0 < s) (hb : exp (2*charge B δ η θ*s) ≤ 3/2)
    (hc : 0 ≤ C) (hh : 0 ≤ H) (hr : δ⁻¹*H*s ≤ 1/2)
    (hx : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, u t j ∈ grade D.used j)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, ‖u t j‖ ≤ C*H^j)
    (hm : 0 < m) (hn : ∀ t, ∀ j < m, u t j = 0)
    {v : ℝ → Table.Map W} (hv : ContinuousAt v 0)
    (he : ∀ᶠ t in l, N.eval _ (u t m) (v 0) = N.eval _ (u t m) (T θ 0))
    (hf : ∀ᶠ t : ℝ in l, f t = ↑(N.eval _ (∑' j, t^j • u t j) (v t))) :
    Tendsto (fun t : ℝ => ((t:ℂ)^m * divided T θ (u t) m t - f t)/t)
      l (𝓝 0) := by
  have hl := hℓ.trans nhdsWithin_le_nhds
  have hh' : ∀ᶠ t : ℝ in 𝓝 0, H*|t| ≤ 1/2 :=
    ((continuous_const.mul continuous_abs).tendsto 0).eventually_le_const (by norm_num)
  have h := compare hd hq hg hs hb hc hh hr hx hu m hv hl he
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left hl
  have h₁ := (ht.pow (m-1)).mul h
  rw [mul_zero] at h₁
  refine h₁.congr' ?_
  filter_upwards [hf,hu.filter_mono hl,hh'.filter_mono hl,
    (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin).filter_mono hℓ]
    with t hf' hu' h' hne
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr hne)).mpr
  rw [hf',evaluated hc hh hu' h' (hn t),← mul_sub,mul_right_comm,← pow_succ,
    Nat.sub_add_cancel hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
