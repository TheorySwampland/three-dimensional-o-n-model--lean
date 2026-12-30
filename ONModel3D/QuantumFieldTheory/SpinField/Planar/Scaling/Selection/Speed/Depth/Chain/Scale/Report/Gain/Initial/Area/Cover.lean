module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.History
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Step
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The bad mass of a large ring is paid by its area and thickness. A
covering history reads the ring through logarithmic boxes at the next
times. Its few large steps only raise the threshold by an arbitrarily
small power of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference Meet Meet.Sparse
open Meet.Reading (record)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- A common history of at most N steps with screening error ε that
determines T. Each step reads one box of radius n at one of the times
up to K. More than k steps above u only occur with mass c. -/
def Cover (p q : ℕ → Letters A) (n K : ℕ) (T : Pair) (N ε u c : ℝ) (k : ℕ) : Prop :=
  ∃ F : History, Observation F.law T (fun _ => 0) (fun _ => 0) ∧ (F.length:ℝ) ≤ N ∧
    F.Shield ε ∧ ∑ x ∈ Area.crowded F u k, (F.law.p x + F.law.q x) ≤ c ∧
    ∀ i < F.length, ∃ j ≤ K,
      Observation (record (p j) (q j) (box n)) (F.step i).joint.data (fun _ => 0) (fun _ => 0) ∧
      Observation (record (p j) (q j) (box n)) (F.step i).prior.data (fun _ => 0) (fun _ => 0)

theorem mass_le (P : Pair) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) :
    P.mass u ≤ 2 * badMass P (u/4) := by
  rw [Pair.mass,Pair.bad,badMass,sum_filter,sum_filter,mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hm := add_nonneg (P.left x hx) (P.right x hx)
  by_cases hb : u/4 < |contrast (P.p x) (P.q x)|
  · rw [ite_eq_left hb,mul_div_cancel₀ _ two_ne_zero]
    split
    · exact le_rfl
    · exact hm
  rw [ite_eq_right hb,mul_zero]
  rcases hm.eq_or_lt with hz | hz
  · rw [← hz]
    split <;> exact le_rfl
  rw [ite_eq_right (not_not_intro (log_of_contrast hz hu hu' (le_of_not_gt hb)))]

private theorem div_eighth (x v : ℝ) : x/(v/8) = x*(8*v⁻¹) := by
  rw [div_div_eq_mul_div,div_eq_mul_inv,mul_assoc]

private theorem local_mass {P T : Pair} (h : Observation P T (fun _ => 0) (fun _ => 0))
    {v w : ℝ} (hv : 0 < v) (hv' : v ≤ 1) (hw : w ≤ v/8) :
    T.mass v ≤ 16 * v⁻¹ * badMass P w := by
  have h₁ := badMass_observation h (u := v/8) (v := v/4) (by positivity) (by linarith only [hv])
  have h₂ := badMass_antitone P hw
  rw [show v/4-v/8 = v/8 by ring,div_eighth] at h₁
  refine (mass_le T hv.le hv').trans ?_
  have h₃ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 8*v⁻¹ by positivity)
  linarith only [h₁,h₃]

theorem cover_ring {y v ε C : ℝ} {J M : ℕ} (hy : 0 < y) (hy' : y ≤ 1/4)
    (hv' : v ≤ y/10) (hε : 0 < ε) (hC : 1 ≤ C) (hM : 1 ≤ M) : ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ d : ℝ, 0 < d → d ≤ δ → ∀ θ : ℝ, 0 ≤ θ → θ ≤ y/10 →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (p q : ℕ → Letters A) (n K k : ℕ) (T : Pair) (N : ℝ),
        N ≤ C*(1-Real.log d)^J*d^(-(2*y+v)) → (k:ℝ) ≤ C*(1-Real.log d)^J*d^(-(ε/2)) →
        Cover p q n K T N (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k →
        badMass T (d^θ/4) ≤ d^(-(2*y+v+2*θ+2*ε)) *
          (⨆ j : Fin (K+1), badMass (record (p j) (q j) (box n)) (d^(θ+ε))) + d^(4*(M:ℝ)) := by
  obtain ⟨δ₁,hδ₁,hδ₁',h₁⟩ := absorb_log (200*C) J (show 0 < ε/4 by positivity)
  obtain ⟨δ₂,hδ₂,_,h₂⟩ := absorb_log (200*C) J hy
  obtain ⟨δ₃,hδ₃,_,h₃⟩ := absorb_log (40000*C) J one_pos
  refine ⟨min δ₁ (min δ₂ δ₃),by positivity,(min_le_left _ _).trans hδ₁',?_⟩
  intro d hd hdδ θ hθ hθ' A _ _ _ p q n K k T N hN hk ⟨F,hobs,hlen,hshield,hcrowd,hloc⟩
  have hd₁ := (hdδ.trans (min_le_left _ _)).trans hδ₁'
  have e₁ := h₁ d hd (hdδ.trans (min_le_left _ _))
  have e₂ := h₂ d hd (hdδ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have e₃ := h₃ d hd (hdδ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [Real.rpow_one] at e₃
  have hpos (s : ℝ) : 0 < d^s := Real.rpow_pos_of_pos hd s
  have hexp {s t : ℝ} (h : t ≤ s) : d^s ≤ d^t := Real.rpow_le_rpow_of_exponent_ge hd hd₁ h
  have hm : (1:ℝ) ≤ M := by exact_mod_cast hM
  let Q := C*(1-Real.log d)^J
  have hl : 1 ≤ (1-Real.log d)^J :=
    one_le_pow₀ (by linarith only [Real.log_nonpos hd.le hd₁])
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hC hl
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have q₁ : 200*Q*d^(ε/4) ≤ 1 := by simpa only [Q,mul_assoc] using e₁
  have q₂ : 200*Q*d^y ≤ 1 := by simpa only [Q,mul_assoc] using e₂
  have q₃ : 40000*Q*d ≤ 1 := by simpa only [Q,mul_assoc] using e₃
  let z := d^(θ+3*ε/4)
  have hz : 0 < z := hpos _
  have hz₁ : z ≤ 1 := Real.rpow_le_one hd.le hd₁ (by positivity)
  let W := ⨆ j : Fin (K+1), badMass (record (p j) (q j) (box n)) (d^(θ+ε))
  have hbdd : BddAbove (Set.range fun j : Fin (K+1) =>
      badMass (record (p j) (q j) (box n)) (d^(θ+ε))) := Set.finite_range _ |>.bddAbove
  have hW : 0 ≤ W := Real.iSup_nonneg fun j => sum_nonneg fun x hx =>
    div_nonneg (add_nonneg (Pair.left _ x (mem_filter.mp hx).1)
      (Pair.right _ x (mem_filter.mp hx).1)) zero_le_two
  have hzw : d^(θ+ε) ≤ z/8 := by
    have h : d^(θ+ε) = z*d^(ε/4) := by
      unfold z
      rw [← Real.rpow_add hd]
      congr 1
      ring
    have h' : d^(ε/4) ≤ 1/8 := by
      have := mul_le_mul_of_nonneg_right hQ (hpos (ε/4)).le
      linarith only [this,q₁]
    rw [h]
    have := mul_le_mul_of_nonneg_left h' hz.le
    linarith only [this]
  have hscreen (i : ℕ) (hi : i < F.length) : (F.step i).joint.data.mass z ≤ 16*z⁻¹*W ∧
      (F.step i).prior.data.mass z ≤ 16*z⁻¹*W := by
    obtain ⟨j,hj,ha,hb⟩ := hloc i hi
    have hs := mul_le_mul_of_nonneg_left (le_ciSup hbdd ⟨j,Nat.lt_succ_of_le hj⟩)
      (show 0 ≤ 16*z⁻¹ by positivity)
    exact ⟨(local_mass ha hz hz₁ hzw).trans hs,(local_mass hb hz hz₁ hzw).trans hs⟩
  let a := d^(-(2*y+v))
  have hNa : (F.length:ℝ) ≤ Q*a := hlen.trans hN
  have hη : F.length*(2*d^(5*y)) + k*(2*z) ≤ d^θ/50 := by
    have g₁ : a*d^(5*y) ≤ d^y*d^θ := by
      unfold a
      rw [← Real.rpow_add hd,← Real.rpow_add hd]
      exact hexp (by linarith only [hy,hv',hθ'])
    have g₂ : d^(-(ε/2))*z = d^(ε/4)*d^θ := by
      unfold z
      rw [← Real.rpow_add hd,← Real.rpow_add hd]
      congr 1
      ring
    have g₃ : F.length*(2*d^(5*y)) ≤ 2*Q*(d^y*d^θ) := by
      have g := mul_le_mul_of_nonneg_right hNa (show 0 ≤ 2*d^(5*y) by positivity)
      have g' := mul_le_mul_of_nonneg_left g₁ (show 0 ≤ 2*Q by positivity)
      linarith only [g,g']
    have g₄ : k*(2*z) ≤ 2*Q*(d^(ε/4)*d^θ) := by
      have g := mul_le_mul_of_nonneg_right hk (show 0 ≤ 2*z by positivity)
      rw [← g₂]
      refine g.trans_eq ?_
      change Q*d^(-(ε/2))*(2*z) = _
      ring
    have g₅ := mul_le_mul_of_nonneg_right q₂ (hpos θ).le
    have g₆ := mul_le_mul_of_nonneg_right q₁ (hpos θ).le
    linarith only [g₃,g₄,g₅,g₆]
  have hθ₁ : d^θ ≤ 1 := Real.rpow_le_one hd.le hd₁ hθ
  let D := 800*Q*a*d^(6*(M:ℝ))*d^(-θ)
  have hD : F.length*(2*d^(6*(M:ℝ))) ≤ d^θ/400*D := by
    have g : d^θ*d^(-θ) = 1 := by rw [← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero]
    have g' : d^θ/400*D = 2*Q*a*d^(6*(M:ℝ)) := by
      unfold D
      linear_combination 2*Q*a*d^(6*(M:ℝ))*g
    rw [g']
    have := mul_le_mul_of_nonneg_right hNa (show 0 ≤ 2*d^(6*(M:ℝ)) by positivity)
    linarith only [this]
  have hbad := Area.bad (hpos (5*y)).le hz.le hshield hcrowd hscreen hη
    (by linarith only [hθ₁]) (show 0 < d^θ/400 by positivity) (by linarith only [hθ₁]) hD
    (show 2*(d^θ/50+12*(d^θ/400)) ≤ d^θ/8 by linarith only [(hpos θ)])
  have hT := badMass_observation hobs (u := d^θ/8) (v := d^θ/4) (by positivity)
    (by linarith only [hpos θ])
  rw [show d^θ/4-d^θ/8 = d^θ/8 by ring,div_eighth,← Real.rpow_neg hd.le] at hT
  have hmain : 128*(F.length*(z⁻¹*W))*d^(-θ) ≤ d^(-(2*y+v+2*θ+2*ε))*W := by
    have g : a*z⁻¹*d^(-θ) ≤ d^(ε/4)*d^(-(2*y+v+2*θ+2*ε)) := by
      unfold a z
      rw [← Real.rpow_neg hd.le,← Real.rpow_add hd,← Real.rpow_add hd,← Real.rpow_add hd]
      exact hexp (by linarith only [hε])
    have g₁ := mul_le_mul_of_nonneg_right hNa (show 0 ≤ 128*(z⁻¹*W)*d^(-θ) by positivity)
    have g₂ := mul_le_mul_of_nonneg_left g (show 0 ≤ 128*Q*W by positivity)
    have g₃ := mul_le_mul_of_nonneg_right q₁
      (show 0 ≤ d^(-(2*y+v+2*θ+2*ε))*W by positivity)
    have g₄ : 0 ≤ Q*d^(ε/4)*(d^(-(2*y+v+2*θ+2*ε))*W) := by positivity
    linarith only [g₁,g₂,g₃,g₄]
  have hrest : 4*(d^(6*(M:ℝ))+6*D)*d^(-θ) ≤ d^(4*(M:ℝ)) := by
    have g₁ : a*d^(6*(M:ℝ))*d^(-θ)*d^(-θ) ≤ d*d^(4*(M:ℝ)) := by
      unfold a
      nth_rewrite 5 [← Real.rpow_one d]
      rw [← Real.rpow_add hd,← Real.rpow_add hd,← Real.rpow_add hd,← Real.rpow_add hd]
      exact hexp (by linarith only [hm,hy',hv',hθ'])
    have g₂ : d^(6*(M:ℝ))*d^(-θ) ≤ d*d^(4*(M:ℝ)) := by
      nth_rewrite 3 [← Real.rpow_one d]
      rw [← Real.rpow_add hd,← Real.rpow_add hd]
      exact hexp (by linarith only [hm,hy',hθ'])
    have g₃ := mul_le_mul_of_nonneg_left g₁ (show 0 ≤ 19200*Q by positivity)
    have g₄ := mul_le_mul_of_nonneg_right q₃ (hpos (4*(M:ℝ))).le
    have g₅ := mul_le_mul_of_nonneg_right hQ (show 0 ≤ d*d^(4*(M:ℝ)) by positivity)
    unfold D
    linarith only [g₂,g₃,g₄,g₅,hpos (4*(M:ℝ))]
  have hh := mul_le_mul_of_nonneg_right hbad (show 0 ≤ 8*d^(-θ) by positivity)
  linarith only [hT,hh,hmain,hrest]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
