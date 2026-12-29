module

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

/-! A bounded test loses a fixed exponential factor at each posterior
step. The rate is the same for every report and every local energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Filter MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert positive)
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (pairing)

theorem square_tail {c : ℝ} (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ {N s i : ℕ}, 2*N ≤ s → i ≤ s →
      (i:ℝ)*((1+(s:ℝ))*exp (-(c*((s:ℝ)-N)))) ≤ C*exp (-(c/4*s)) := by
  refine ⟨((2:ℕ).factorial:ℝ)/(c/4)^2*exp (c/4),by positivity,?_⟩
  intro N s i hN hi
  have hx : 0 ≤ (s:ℝ) := Nat.cast_nonneg _
  have hi' : (i:ℝ) ≤ 1+s := (Nat.cast_le.mpr hi).trans (le_add_of_nonneg_left zero_le_one)
  have hN' : (N:ℝ)*2 ≤ s := by exact_mod_cast (Nat.mul_comm N 2).trans_le hN
  have he : exp (-(c*((s:ℝ)-N))) ≤ exp (-(2*(c/4)*s)) := by
    refine Real.exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hN' hc.le]
  calc
    _ ≤ (1+(s:ℝ))*((1+(s:ℝ))*exp (-(2*(c/4)*s))) := by gcongr
    _ = (1+(s:ℝ))^2*exp (-(2*(c/4)*s)) := by ring
    _ ≤ _ := polynomial_exp 2 (by positivity) hx

theorem root_rate {C : ℝ} (hC : 0 < C) (N k : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    Real.sqrt (C*Real.sqrt (((N:ℝ)+1)/2^k)*B*B) ≤
      (1+C)*(1+(N:ℝ))*exp (-(Real.log 2/4*k))*B := by
  let x := 1+(N:ℝ)
  let e := exp (-(Real.log 2/4*k))
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have he : e^4 = ((2:ℝ)^k)⁻¹ := by
    unfold e
    rw [← Real.exp_natCast_mul,← Real.exp_log (pow_pos (zero_lt_two (α := ℝ)) k),← Real.exp_neg,
      Real.log_pow]
    congr 1
    push_cast
    ring
  have he₀ : 0 ≤ e := Real.exp_nonneg _
  have h₁ : Real.sqrt (((N:ℝ)+1)/2^k) ≤ (x*e^2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,← pow_mul,he,div_eq_mul_inv,add_comm (N:ℝ)]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hx two_ne_zero) (by positivity)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  have h₂ : C ≤ (1+C)^2 := by nlinarith only [hC]
  have h₃ : x ≤ x^2 := le_self_pow₀ hx two_ne_zero
  calc
    _ ≤ C*(x*e^2)*B*B := by gcongr
    _ ≤ (1+C)^2*(x^2*e^2)*B*B := by gcongr
    _ = _ := by unfold x e; ring

theorem time {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε T : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, K.push (q j) = q (j+1)) → i ≤ t → 2*N ≤ s → i ≤ s → 4 ≤ s → 0 ≤ T →
      ∀ f : Word A N → ℝ, (∀ x, |f x| ≤ T) → ∀ G : Word A (Tree.combine s r) → ℝ,
      |pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i) G| ≤
        C*(1+(N:ℝ))*exp (-(ω*i))*T*Meet.Mixing.second (q i) (box (Tree.combine s r)) G := by
  obtain ⟨C₁,hC₁,hdec⟩ := Temporal.decay hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hdec
  obtain ⟨η,C₂,c,hη,hC₂,hc,hsp⟩ := Spatial.approximation hν
  obtain ⟨C₃,hC₃,htail⟩ := square_tail hc
  let a := Real.log 2/4
  have ha : 0 < a := div_pos (Real.log_pos one_lt_two) (by norm_num)
  let ω := min a (c/4)
  have hω : 0 < ω := lt_min ha (by positivity)
  let C₄ := 1+(1+C₁)*exp a
  have hC₄ : 1 ≤ C₄ := le_add_of_nonneg_right (by positivity)
  refine ⟨η,hη,L₀,4*(C₄+C₂*C₃),by positivity,ω,hω,?_⟩
  intro A _ _ _ _ r N s t i K q κ ε T hK hκ hq h ho hr hε hreal hs hi hN his h4 hT f hf G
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
      refine (hj.trans (root_rate hC₁ N j hB)).trans ?_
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
    refine (hsp hK hκ hq h f₀ hs' hB hb hε (fun j hj _ => hv j (hj.trans_le hi) s h4)).trans ?_
    calc
      _ = C₂*((i:ℝ)*((1+(s:ℝ))*exp (-(c*((s:ℝ)-N)))))*(2*T) := by ring
      _ ≤ C₂*(C₃*exp (-(c/4*s)))*(2*T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (htail hN his) hC₂.le) hB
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
  rw [← pairing_center hK hκ hq h f (Meet.Mixing.mean (q 0) (box N) f)]
  refine (pairing_norm hK (hpos i) s _ G).trans ?_
  have hG : 0 ≤ Meet.Mixing.second (q i) (box (Tree.combine s r)) G := Real.sqrt_nonneg _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hY zero_le_two) hG).trans_eq ?_
  unfold e
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
