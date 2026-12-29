module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Interior.Interval
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cut a normalized test at a height growing with the time or with
the distance. Both parts then decay against a higher moment of the
local energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory NonGaussian Reference
open Meet.Reading (positive record)
open Meet.Taylor (table)
open Real (conjExponent exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant (clip abs_clip_le_cut)
open Gain.Interior (Interval pairing shell outside)
open UniqueCFT.Report (Law)

theorem second_le {Ω : Type} [Fintype Ω] (P : Law Ω) {k : ℕ} (hk : 0 < k) (G : Ω → ℝ)
    {E : ℝ} (hE : 0 ≤ E) (hG : P.mean (fun x => |G x|^(2*k)) ≤ E^(2*k)) :
    Real.sqrt (P.mean (fun x => G x^2)) ≤ E := by
  refine Real.sqrt_le_iff.mpr ⟨hE,?_⟩
  refine (pow_le_pow_iff_left₀ (P.mean_nonneg fun _ => sq_nonneg _) (sq_nonneg E) hk.ne').mp ?_
  rw [← pow_mul]
  refine le_trans ?_ hG
  have hw : ∑ x, P.mass x = 1 := P.total
  have hh := Real.pow_arith_mean_le_arith_mean_pow univ P.mass (fun x => G x^2)
    (fun x _ => (P.positive x).le) hw (fun _ _ => sq_nonneg _) k
  refine hh.trans_eq (sum_congr rfl fun x _ => ?_)
  change _ = P.mass x*|G x|^(2*k)
  rw [pow_mul |G x|,sq_abs]

private theorem merge {a b C D x E ω θ : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) (hE : 0 ≤ E)
    (ha : a ≤ C*exp (-(ω*x))*exp (ω/2*x)*E) (hb : b ≤ D*exp (ω/2*x)^(-θ)*E)
    (hω : 0 < ω) (hθ : θ ≤ 1) : a+b ≤ (C+D)*exp (-(ω/2*θ*x))*E := by
  have hz : 0 ≤ ω/2*x := by positivity
  have h₁ : exp (-(ω*x))*exp (ω/2*x) ≤ exp (-(ω/2*θ*x)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hθ hz]
  have h₂ : exp (ω/2*x)^(-θ) = exp (-(ω/2*θ*x)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  rw [h₂] at hb
  calc
    _ ≤ C*(exp (-(ω*x))*exp (ω/2*x))*E+D*exp (-(ω/2*θ*x))*E := by
      rw [← mul_assoc C]
      exact add_le_add ha hb
    _ ≤ C*exp (-(ω/2*θ*x))*E+D*exp (-(ω/2*θ*x))*E := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hC) hE) le_rfl
    _ = _ := by ring

theorem decay {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N s t i j a : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ ε d : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t j a d p q)
      (h : N ≤ s) (f : Word A N → ℝ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → i < t → 2*N ≤ s → i ≤ s → 4 ≤ s →
      mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1 →
      let hq := positive (I.right i) hκ
      let X := Spatial.clipped hc hκ I.right h f i
      (∀ (G : Word A (Tree.combine s r) → ℝ) (E : ℝ), 0 ≤ E →
        (table (q i) hq (box (Tree.combine s r))).mean (fun x => |G x|^(2*k)) ≤ E^(2*k) →
        |pairing hc hq s X G| ≤ C*(1+(N:ℝ))*exp (-(ω*i))*E) ∧
      ∀ (n : ℕ) (g : (↥(shell r n s) → A) → ℝ) (E : ℝ), 8*N ≤ n → i ≤ n → n ≤ s → 40 ≤ n → 0 ≤ E →
        (table (q i) hq (shell r n s)).mean (fun x => |g x|^(2*k)) ≤ E^(2*k) →
        |pairing hc hq s X (outside r n s g)| ≤ C*exp (-(ω*n))*E := by
  obtain ⟨η₁,hη₁,L₀,C₁,hC₁,ω₁,hω₁,htime⟩ := time hν
  obtain ⟨η₂,hη₂,C₂,hC₂,ω₂,hω₂,hspace⟩ := space hν
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,L₀,fun k hk => ?_⟩
  let θ := margin k
  have hθ : 0 < θ := margin_pos hk
  have hθ' : θ ≤ 1 := margin_le hk
  let ω := min (ω₁/2*θ) (ω₂/2*θ)
  have hω : 0 < ω := lt_min (by positivity) (by positivity)
  refine ⟨C₁+C₂+4,by positivity,ω,hω,?_⟩
  intro A _ _ _ _ r N s t i j a K p q κ ε d hK hκ I h f ho hr hε hi hN his hs hf hq X
  have hstep : ∀ l < t, K.push (q l) = q (l+1) := fun l hl => (I.step l hl).2
  have hsplit (T : ℝ) (G : Word A (Tree.combine s r) → ℝ) : pairing hK hq s X G =
      pairing hK hq s (Spatial.clipped hK hκ I.right h (clip T f) i) G +
        pairing hK hq s (Spatial.clipped hK hκ I.right h (f-clip T f) i) G := by
    rw [clipped_sub,pairing_sub]
    exact (add_sub_cancel _ _).symm
  constructor
  · intro G E hE hG
    let T := exp (ω₁/2*i)
    have hT : 0 < T := Real.exp_pos _
    have h₁ := htime hK hκ I.right h ho hr (hε.trans (min_le_left _ _)) I.initial hstep hi.le
      hN his hs hT.le (clip T f) (abs_clip_le_cut hT.le f) G
    have h₂ := remainder hK hκ I.right h f hstep i hi.le hk hf hT G hE hG
    have hx : 1 ≤ 1+(N:ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
      (second_le (table (q i) hq _) (by omega) G hE hG) (by positivity))
    rw [hsplit T]
    refine (abs_add_le _ _).trans ((merge (C := C₁*(1+(N:ℝ))) (x := i) (by positivity)
      (Nat.cast_nonneg _) hE h₃ h₂ hω₁ hθ').trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _))))
      (Real.exp_nonneg _) (by positivity)) hE
    nlinarith only [hx,hC₂,mul_nonneg hC₂.le (zero_le_one.trans hx)]
  · intro n g E hN' hin hns hn hE hg
    let T := exp (ω₂/2*n)
    have hT : 0 < T := Real.exp_pos _
    have h₁ := hspace hK hκ I.right h (hε.trans (min_le_right _ _)) I.initial I.visits hstep hi
      hN' hin hns hn hT.le (clip T f) (abs_clip_le_cut hT.le f) g
    have hG : (table (q i) hq (box (Tree.combine s r))).mean
        (fun x => |outside r n s g x|^(2*k)) ≤ E^(2*k) :=
      (mean_lift hq sdiff_subset (fun x => |g x|^(2*k))).trans_le hg
    have h₂ := remainder hK hκ I.right h f hstep i hi.le hk hf hT _ hE hG
    have h₃ := h₁.trans (mul_le_mul_of_nonneg_left
      (second_le (table (q i) hq _) (by omega) g hE hg) (by positivity))
    rw [hsplit T]
    refine (abs_add_le _ _).trans ((merge (C := C₂) (x := n) hC₂.le
      (Nat.cast_nonneg _) hE h₃ h₂ hω₂ hθ').trans ?_)
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _))))
      (Real.exp_nonneg _) (by positivity)) hE
    linarith only [hC₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
