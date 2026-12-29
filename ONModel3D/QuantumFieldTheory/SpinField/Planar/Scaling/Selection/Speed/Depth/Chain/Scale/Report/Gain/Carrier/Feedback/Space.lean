module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Time
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Clip.Rate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation.Remote
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded test hardly sees a local energy placed outside a large
box. The same rate holds at every time not exceeding the box radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open MeasureTheory NonGaussian Reference
open Meet.Reading (Hilbert positive)
open Real (exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (pairing shell outside)

private theorem local_tail {c : ℝ} (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ {N m n s i : ℕ}, 8*N ≤ n → n/2 ≤ m → m ≤ s → i ≤ n → n ≤ s → 16 ≤ n →
      (i:ℝ)*((1+(m:ℝ))*exp (-(c*((m:ℝ)-N)))) ≤ C*exp (-(c/16*n)) := by
  obtain ⟨C,hC,h⟩ := square_tail hc
  let D := ((1:ℕ).factorial:ℝ)/(c/32)^1*exp (c/32)
  refine ⟨5*C,by positivity,?_⟩
  intro N m n s i hN hm hms hi hns hn
  have hN' : 2*N ≤ m := by omega
  have hi' : i ≤ 5*m := by omega
  have hi'' : (i:ℝ) ≤ 5*m := by exact_mod_cast hi'
  have hh := h (i := m) hN' le_rfl
  have hmn : (n:ℝ) ≤ 4*m := by exact_mod_cast (show n ≤ 4*m by omega)
  calc
    _ ≤ (5*m)*((1+(m:ℝ))*exp (-(c*((m:ℝ)-N)))) :=
      mul_le_mul_of_nonneg_right hi'' (by positivity)
    _ = 5*(m*((1+(m:ℝ))*exp (-(c*((m:ℝ)-N))))) := by ring
    _ ≤ 5*(C*exp (-(c/4*m))) := mul_le_mul_of_nonneg_left hh (by norm_num)
    _ ≤ 5*(C*exp (-(c/16*n))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg ?_)) hC.le) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left hmn hc.le]
    _ = _ := by ring

theorem space {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {r N n s t i L₀ : ℕ} {K : Channel (width r) A} {q : ℕ → Letters A} {κ ε T : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ) (h : N ≤ s),
      ε ≤ η → Temporal.Realized ν hc (q 0) ε L₀ t →
      (∀ j < t, ∀ l ≥ 4, Tree.Visits ν (q j).toMeasure id (Meet.Terminal.rule hc) l ε) →
      (∀ j < t, K.push (q j) = q (j+1)) → i < t → 8*N ≤ n → i ≤ n → n ≤ s → 40 ≤ n → 0 ≤ T →
      ∀ f : Word A N → ℝ, (∀ x, |f x| ≤ T) → ∀ g : (↥(shell r n s) → A) → ℝ,
      |pairing hc (positive (hq i) hκ) s (Spatial.clipped hc hκ hq h f i) (outside r n s g)| ≤
        C*exp (-(ω*n))*T*Meet.Mixing.second (q i) (shell r n s) g := by
  obtain ⟨η₁,C₁,c₁,hη₁,hC₁,hc₁,hsp⟩ := Spatial.approximation hν
  obtain ⟨η₂,C₂,c₂,hη₂,hC₂,hc₂,hout⟩ := Gain.Interior.discard hν
  obtain ⟨D₁,hD₁,h₁⟩ := local_tail hc₁
  let D₂ := ((1:ℕ).factorial:ℝ)/(c₂/4)^1*exp (c₂/4)
  have hD₂ : 0 < D₂ := by unfold D₂; positivity
  let ω := min (c₁/16) (c₂/4)
  have hω : 0 < ω := lt_min (by positivity) (by positivity)
  refine ⟨min η₁ η₂,lt_min hη₁ hη₂,4*(C₁*D₁)+C₂*D₂,by positivity,ω,hω,?_⟩
  intro A _ _ _ _ r N n s t i L₀ K q κ ε T hK hκ hq h hε hreal hvis hs hi hN hin hns hn hT f hf g
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  obtain ⟨_,hv⟩ := hreal
  let hpos := fun j => positive (hq j) hκ
  have hs' : ∀ j < i, K.push (q j) = q (j+1) := fun j hj => hs j (hj.trans hi)
  let m := n/2
  have hNm : N ≤ m := by unfold m; omega
  have hmn : m ≤ n := by unfold m; omega
  let F := (Hilbert.tests (q 0)).expand (box N) f
  let X := Spatial.tower hpos F i hs'
  let Y (j : ℕ) (hj : N ≤ j) :=
    (Hilbert.tests (q i)).expand (box j) (Spatial.clipped hK hκ hq hj f i)
  let e := exp (-(ω*n))
  have hY (j : ℕ) (hj : N ≤ j) (hj₁ : n/2 ≤ j) (hj₂ : j ≤ s) : ‖X-Y j hj‖ ≤ C₁*D₁*e*T := by
    refine (hsp hK hκ hq hj f hs' hT hf (hε.trans (min_le_left _ _))
      (fun l hl _ => hv l (hl.trans hi) j (by omega))).trans ?_
    calc
      _ = C₁*((i:ℝ)*((1+(j:ℝ))*exp (-(c₁*((j:ℝ)-N)))))*T := by ring
      _ ≤ C₁*(D₁*exp (-(c₁/16*n)))*T := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h₁ hN hj₁ hj₂ hin hns (by omega)) hC₁.le) hT
      _ ≤ C₁*(D₁*e)*T := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))) hD₁.le) hC₁.le) hT
      _ = _ := by ring
  have hdiff : ‖Y s h-Y m hNm‖ ≤ 2*(C₁*D₁)*e*T := by
    calc
      _ = ‖(X-Y m hNm)-(X-Y s h)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := norm_sub_le _ _
      _ ≤ C₁*D₁*e*T+C₁*D₁*e*T := add_le_add (hY m hNm le_rfl (hmn.trans hns))
        (hY s h ((Nat.div_le_self _ _).trans hns) le_rfl)
      _ = _ := by ring
  let F₀ := Spatial.clipped hK hκ hq hNm f i
  have hb : ∀ x, |F₀ x| ≤ T := Variation.bound hκ hq
    (Critical.Cut.box_subset (Tree.le_combine m r)) (Meet.Terminal.support hK m)
    (fun x => f (Meet.Reading.project (Critical.Cut.box_subset hNm) x)) (fun _ => hf _) i
  have ho := hout hK (hpos i) (q i) hmn hns (Spatial.clipped hK hκ hq h f i) F₀ g
    (fun hj => Meet.Separation.relax (hvis i hi n (by omega)) (hε.trans (min_le_right _ _))) hT hb
  rw [Gain.Interior.difference] at ho
  refine ho.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have hmn' : (m:ℝ)*2 ≤ n := by exact_mod_cast (show m*2 ≤ n by unfold m; omega)
  have hfar : (1+(n:ℝ))*exp (-(c₂*((n:ℝ)-m))) ≤ D₂*e := by
    calc
      _ ≤ (1+(n:ℝ))^1*exp (-(2*(c₂/4)*n)) := by
        rw [pow_one]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by positivity)
        linarith only [mul_le_mul_of_nonneg_left hmn' hc₂.le]
      _ ≤ D₂*exp (-(c₂/4*n)) := polynomial_exp 1 (by positivity) (Nat.cast_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg _)))) hD₂.le
  calc
    _ ≤ 2*(2*(C₁*D₁)*e*T)+C₂*(D₂*e)*T := by
      refine add_le_add (mul_le_mul_of_nonneg_left hdiff zero_le_two)
        (mul_le_mul_of_nonneg_right ?_ hT)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfar hC₂.le
    _ = _ := by unfold e; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
