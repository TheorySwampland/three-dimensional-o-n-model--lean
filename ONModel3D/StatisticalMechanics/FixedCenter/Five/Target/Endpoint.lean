module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transfer.Replace
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Passage.Response

/-! At fixed exterior radii, the endpoint chosen from the negative marginal
may be raised on a random subset. The pointwise replacement comparison
remains valid for the same subset in the ordered coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target

open MeasureTheory
open Split (avg law plus_weight minus_weight)
open Exchange (Cost high)
open Closure (q p slack)
open Moderate.Exchange (tableGain continuous_tableGain continuous_price)
open Amplify (raised bad edge endpoint)
open Transfer (extra)
open Passage (Ready work price)

variable {N : ℕ+} {D CL : ℝ} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {P : Outer.Table N V E} {d : V → ℝ} {t b h Y : ℝ}
  {π : Measure ((V → ℝ) × (V → ℝ))} {l : ℕ}

def epsilon : ℝ := slack / (4*p)

theorem epsilon_pos : 0 < epsilon := by norm_num [epsilon,slack,p,q]

theorem p_pos : 0 < p := zero_lt_one.trans Closure.p_gt

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem small_shift (ht : 0 < t) {s : E → ℝ} (hs : ∀ e, |s e| ≤ t)
    (hl : Closure.scale l t ≤ 1) (e : E) : |(2:ℝ)^l * s e| ≤ 1/2 := by
  have h : 0 ≤ (2:ℝ)^l := by positivity
  rw [abs_mul, abs_of_nonneg h]
  refine (mul_le_mul_of_nonneg_left (hs e) h).trans ?_
  unfold Closure.scale at hl
  linarith only [hl, mul_le_mul_of_nonneg_right Closure.p_gt.le (mul_nonneg h ht.le)]

theorem endpoints (r : Ready P.u P.v P.J P.s d D t b h Y π) :
    ∀ᵐ z ∂π, z ∈ Set.Icc 0 d ×ˢ Set.Icc 0 d :=
  r.opt.toIsPlan.ae_prod ((plus_weight _ _ P.ferro _ _).ae_mem r.box)
    ((minus_weight _ _ P.ferro _ _).ae_mem r.box)

theorem replace_integral (A : Cost N D) (l : ℕ)
    (r : Ready P.u P.v P.J P.s d D t b h Y π) :
    p * (∫ z, tableGain P.u P.v P.J (fun e => 2^l * P.s e) (raised (bad h z) d z.2) ∂π) ≤
      avg d (P.negative d) (A.replacement P.u P.v P.J P.s l t) +
        extra A t * (∫ z, ((bad h z).card : ℝ) ∂π) := by
  have := r.prob
  have hz := endpoints (P := P) r
  let y := fun e => 2^l * P.s e
  let H := A.replacement P.u P.v P.J P.s l t
  have hi := Amplify.integrable_raised_gain r.net y hz h
  have hg : Continuous H := continuous_price P.ferro _ _ _ _ _
  have hj := r.opt.toIsPlan.integrable_snd
    ((minus_weight P.u P.v P.ferro P.s d).integrable r.box hg.continuousOn)
  have hk : Integrable (fun z => ((bad h z).card : ℝ)) π :=
    Amplify.integrable_card (Amplify.measurable_bad h)
  have hr := integral_mono_ae (hi.const_mul p) (hj.add (hk.const_mul (extra A t)))
    (hz.mono fun z hw => Transfer.replace r.net r.box A P.s l t (bad h z) hw.2)
  rw [integral_const_mul] at hr
  simp only [Pi.add_apply] at hr
  rw [integral_add hj (hk.const_mul _), integral_const_mul,
    r.opt.toIsPlan.integral_snd hg.aestronglyMeasurable] at hr
  exact hr

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Target
end
