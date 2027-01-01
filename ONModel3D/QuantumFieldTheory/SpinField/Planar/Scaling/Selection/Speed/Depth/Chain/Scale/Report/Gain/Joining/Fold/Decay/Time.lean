module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Compression
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Reverse.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Signed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The centered predictor contracts for arbitrary tests on the full
finite box. Its initial moment can be taken twice the output moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay

open Finset MeasureTheory Reference Reverse
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Filter NonGaussian Real

private theorem full_low {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε T : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → i ≤ s → 4 ≤ s → 0 ≤ T →
      ∀ f : Word A N → ℝ, (∀ x, |f x| ≤ T) →
      normAt (q i) 2 (centered hc hκ hq h i f) ≤ C*(1+(N:ℝ))*exp (-(ω*i))*T := by
  obtain ⟨C₁,hC₁,hdec⟩ := Temporal.decay hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hdec
  obtain ⟨η,C₂,c,hη,hC₂,hc,hsp⟩ := approximation hν
  obtain ⟨C₃,hC₃,htail⟩ := Feedback.square_tail hc
  let a := Real.log 2/4
  have ha : 0 < a := div_pos (Real.log_pos one_lt_two) (by norm_num)
  let ω := min a (c/4)
  have hω : 0 < ω := lt_min ha (by positivity)
  let C₄ := 1+(1+C₁)*exp a
  have hC₄ : 1 ≤ C₄ := le_add_of_nonneg_right (by positivity)
  refine ⟨η,hη,L₀,2*(C₄+C₂*C₃),by positivity,ω,hω,?_⟩
  intro A _ _ _ _ r N s t i K q κ ε T hK hκ hq h ho hr hε hreal hs hi his h4 hT f hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨⟨L,hL,P,hP⟩,hv⟩ := hreal
  let hpos := fun j => positive (hq j) hκ
  let f₀ := fun x => f x - Meet.Mixing.mean (q 0) (box N) f
  obtain ⟨hzero,hb⟩ := Temporal.center (hpos 0) f hf
  have hB : 0 ≤ 2*T := by positivity
  have hs' : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans_le hi)
  let F := (Hilbert.tests (q 0)).expand (box N) f₀
  let X := Spatial.tower hpos F i hs'
  let Y := (Hilbert.tests (q i)).expand (box s) (Spatial.clipped hK hκ hq h f₀ i)
  let e := exp (-(ω*i))
  have hx : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hX : ‖X‖ ≤ C₄*(1+(N:ℝ))*e*(2*T) := by
    cases i with
    | zero =>
      have hF : ‖F‖ ≤ 2*T := by
        unfold F
        rw [← Meet.Fisher.expand_second (hpos 0)]
        refine Real.sqrt_le_iff.mpr ⟨hB,?_⟩
        refine ((Meet.Taylor.table (q 0) (hpos 0) (box N)).mean_mono fun x => ?_).trans_eq
          (UniqueCFT.Report.Law.mean_const _ ((2*T)^2))
        exact (sq_abs (f₀ x)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
      have he : e = 1 := by unfold e; simp
      rw [he,mul_one]
      exact hF.trans (le_mul_of_one_le_left hB (one_le_mul_of_one_le_of_one_le hC₄ hx))
    | succ j =>
      have hj := Real.le_sqrt_of_sq_le (hL₀ L hL P hP hK ho hr hpos hs' f₀ hB hb hzero)
      refine (hj.trans (Feedback.root_rate hC₁ N j hB)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ hB
      have he : exp (-(a*j)) ≤ exp a*e := by
        unfold e
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        push_cast
        have h₀ : ω ≤ a := min_le_left _ _
        nlinarith only [mul_le_mul_of_nonneg_right h₀
          (add_nonneg (Nat.cast_nonneg (α := ℝ) j) zero_le_one)]
      calc
        _ ≤ (1+C₁)*(1+(N:ℝ))*(exp a*e) := mul_le_mul_of_nonneg_left he (by positivity)
        _ = (1+C₁)*exp a*(1+(N:ℝ))*e := by ring
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity))
            (Real.exp_nonneg _)
          exact le_add_of_nonneg_left zero_le_one
  have hXY : ‖X-Y‖ ≤ C₂*C₃*e*(2*T) := by
    refine (hsp hK hκ hq h hr f₀ hs' hB hb hε (fun j hj _ => hv j (hj.trans_le hi) s h4)).trans ?_
    calc
      _ = C₂*((i:ℝ)*((1+(s:ℝ))*exp (-(c*((s:ℝ)-((s/2:ℕ):ℝ))))))*(2*T) := by ring
      _ ≤ C₂*(C₃*exp (-(c/4*s)))*(2*T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htail (show 2*(s/2) ≤ s by omega) his) hC₂.le) hB
      _ ≤ C₂*(C₃*e)*(2*T) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC₃.le) hC₂.le) hB
        exact mul_le_mul (min_le_right _ _) (Nat.cast_le.mpr his) (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring
  have hY : ‖Y‖ ≤ 2*(C₄+C₂*C₃)*(1+(N:ℝ))*e*T := by
    calc
      _ = ‖X-(X-Y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖X‖+‖X-Y‖ := norm_sub_le _ _
      _ ≤ C₄*(1+(N:ℝ))*e*(2*T)+C₂*C₃*e*(2*T) := add_le_add hX hXY
      _ ≤ C₄*(1+(N:ℝ))*e*(2*T)+C₂*C₃*(1+(N:ℝ))*e*(2*T) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (by positivity) hx) (Real.exp_nonneg _)) hB)
      _ = _ := by ring
  rw [normAt_two,centered_apply]
  exact hY

theorem full_time {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → i ≤ s → 4 ≤ s →
      ∀ f : Test A N, normAt (q i) k (centered hc hκ hq h i f) ≤
        C*(1+(N:ℝ))*exp (-(ω*i))*normAt (q 0) (2*k) f := by
  obtain ⟨η,hη,L₀,C,hC,ω,hω,h⟩ := full_low hν
  refine ⟨η,hη,L₀,fun k hk => ⟨C+2,by positivity,ω/(2*k),by positivity,?_⟩⟩
  intro A _ _ _ _ r N s t i K q κ ε hc hκ hq hN ho hr hε hreal hs hi his h4 f
  have hstep : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans_le hi)
  have he := interpolate (k := k) hk (show 0 ≤ C*(1+(N:ℝ)) by positivity)
    (centered hc hκ hq hN i) (fun _ hk' => centered_norm hc hκ hq hstep hN hk')
    (fun g _ hB hg => h hc hκ hq hN ho hr hε hreal hs hi his h4 hB g hg) f
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
    linarith only [Nat.cast_nonneg (α := ℝ) N]) (Real.exp_pos _).le) (normAt_nonneg _ _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Decay
end
