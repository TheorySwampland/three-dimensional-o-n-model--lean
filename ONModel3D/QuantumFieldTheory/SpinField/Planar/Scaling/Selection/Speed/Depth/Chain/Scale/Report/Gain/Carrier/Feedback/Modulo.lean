module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Telescope
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Energy
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Shift
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Equivalent local vectors have the same feedback up to an
exponential error in the window. The boundary translates are far
from the test and are charged by its spatial decay. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback

open Finset MeasureTheory NonGaussian Reference
open Critical (mem_box_norm)
open Meet.Reading (Hilbert positive project record)
open Meet.Restart.Layer (translate)
open Meet.Taylor (table)
open Real (conjExponent exp)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos mem_move_box)
open Gain.Interior (Interval pairing shell outside)
open StatisticalMechanics (moveIndex)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical InnerProductSpace ENNReal

private theorem edge {r s l : ℕ} {u : Site} (hs : 80 ≤ s) (hl : l ≤ Tree.combine s r/16)
    (h₁ : ((3*Tree.combine s r/4:ℕ):ℝ) < ‖u‖+1) (h₂ : ‖u‖ ≤ ((3*Tree.combine s r/4:ℕ):ℝ)+1) :
    StatisticalMechanics.move u (box l) ⊆ shell r (s/2) s := by
  intro i hi
  have h₃ := (mem_move_box ..).mp hi
  have h₄ : ‖i‖ ≤ ‖i-u‖+‖u‖ := by
    have := norm_add_le (i-u) u
    rwa [sub_add_cancel] at this
  have h₅ : ‖u‖ ≤ ‖i‖+‖i-u‖ := by
    have := norm_sub_le i (i-u)
    rwa [sub_sub_cancel] at this
  have hw : 2*r+1 = width r := rfl
  have hsw := Nat.mul_le_mul_right (width r) hs
  have hhalf := Nat.mul_le_mul_right (width r) (show 2*(s/2) ≤ s by omega)
  rw [Nat.mul_assoc] at hhalf
  refine mem_sdiff.mpr ⟨mem_box_norm.mpr ?_,fun hi' => ?_⟩
  · have hh : 3*Tree.combine s r/4+1+l ≤ Tree.combine s r := by unfold Tree.combine at *; omega
    have hh' : ((3*Tree.combine s r/4:ℕ):ℝ)+1+l ≤ (Tree.combine s r:ℕ) := by exact_mod_cast hh
    linarith only [hh',h₂,h₃,h₄]
  · have h₆ := mem_box_norm.mp hi'
    have hh : Tree.combine (s/2) r+l+1 ≤ 3*Tree.combine s r/4 := by unfold Tree.combine at *; omega
    have hh' : ((Tree.combine (s/2) r:ℕ):ℝ)+l+1 ≤ (3*Tree.combine s r/4:ℕ) := by exact_mod_cast hh
    linarith only [hh',h₁,h₃,h₅,h₆]

private theorem volume (s r : ℕ) :
    ((box (3*Tree.combine s r/4)).card:ℝ) ≤ 8*(width r:ℝ)^3*(1+(s:ℝ))^3 := by
  have h : 2*(3*Tree.combine s r/4)+1 ≤ 2*(width r*(1+s)) := by
    have hw : 2*r+1 = width r := rfl
    have hx : width r*(1+s) = width r+s*width r := by ring
    unfold Tree.combine
    rw [hx]
    omega
  rw [box_card]
  calc
    _ ≤ ((2*(width r*(1+s)):ℕ):ℝ)^3 := by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr h) 3
    _ = _ := by push_cast; ring

theorem modulo {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ d₀ > (0:ℝ), ∀ r m : ℕ, ∃ C > (0:ℝ), ∃ ω > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {N s t i j a : ℕ} {K : Channel (width r) A} {p q : ℕ → Letters A} {κ ε d T D : ℝ}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (I : Interval ν hc κ ε L₀ t j a d p q)
      (h : N ≤ s) (f : Word A N → ℝ),
      (0:Site) ∉ K.cell → 0 < r → ε ≤ η → i < t → 16*N ≤ s → 2*i ≤ s → 80 ≤ s →
      mixtureMoment (record (p 0) (q 0) (box N)) (conjExponent (k:ℝ)) f ≤ 1 →
      0 ≤ T → (∀ x, |f x| ≤ T) → 0 ≤ D → ∀ (hQ : Homogeneous (q i)) {v w : ∀ l, Word A l → ℝ},
      Decays (q i) (2*k) d₀ D v → Decays (q i) (2*k) d₀ D w → Modulo hQ k m d₀ D v w →
      let X := Spatial.clipped hc hκ I.right h f i
      |pairing hc (positive (I.right i) hκ) s X (energy v (Tree.combine s r))-
        pairing hc (positive (I.right i) hκ) s X (energy w (Tree.combine s r))| ≤
        C*(1+(s:ℝ))^3*exp (-(ω*s))*(1+T)*D := by
  obtain ⟨η,hη,L₀,hdecay⟩ := decay hν
  refine ⟨η,hη,L₀,fun k hk d₀ hd₀ r m => ?_⟩
  obtain ⟨C₁,hC₁,ω₁,hω₁,hfar⟩ := hdecay k hk
  let ω := min (d₀/16) (ω₁/4)
  have hω : 0 < ω := lt_min (by positivity) (by positivity)
  let W := 8*(width r:ℝ)^3
  refine ⟨W*(4+4*m+2*m*C₁),by have := width_pos r; positivity,ω,hω,?_⟩
  intro A _ _ _ _ N s t i j a K p q κ ε d T D hc hκ I h f ho hr hε hi hN his hs hf hT hfT hD hQ
    v w hv hw hmod X
  obtain ⟨_,hspace⟩ := hfar hc hκ I h f ho hr hε hi (by omega) (by omega) (by omega) hf
  let hq := positive (I.right i) hκ
  have hX : ∀ x, |X x| ≤ T := Variation.bound hκ I.right
    (Critical.Cut.box_subset (Tree.le_combine s r)) (Meet.Terminal.support hc s)
    (fun x => f (project (Critical.Cut.box_subset h) x)) (fun _ => hfT _) i
  obtain ⟨Φ,hΦ,hone,hpair⟩ := vector hc hq s X hT hX
  obtain ⟨c,e,b,he,hb,heq⟩ := hmod
  let n := Tree.combine s r
  let B := C₁*exp (-(ω₁*(s/2:ℕ)))*D
  have hB : 0 ≤ B := by unfold B; positivity
  have hedge (a : Fin m) (u : Site)
      (hu : (u ∈ box (3*n/4) ∧ u-e a ∉ box (3*n/4)) ∨ (u ∉ box (3*n/4) ∧ u-e a ∈ box (3*n/4))) :
      |⟪Φ,translate hQ u (cutoff (q i) (b a) n)⟫_ℝ| ≤ B := by
    obtain ⟨h₁,h₂⟩ := shift_boundary (he a) hu
    unfold cutoff
    rw [map_sum,inner_sum]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hl (l : ℕ) (hl : l ∈ range (n/16+1)) :
        |⟪Φ,translate hQ u ((Hilbert.tests (q i)).expand (box l) (b a l))⟫_ℝ| ≤
          C₁*exp (-(ω₁*(s/2:ℕ)))*layer_size (q i) (2*k) (b a) l := by
      have hsub := edge hs (Nat.lt_succ_iff.mp (mem_range.mp hl)) h₁ h₂
      let g₀ := fun y => b a l (project hsub y ∘ moveIndex u (box l))
      have hx : translate hQ u ((Hilbert.tests (q i)).expand (box l) (b a l)) =
          (Hilbert.tests (q i)).expand (box n) (outside r (s/2) s g₀) := by
        rw [Meet.Restart.Layer.translate_expand,
          Meet.Reading.Tests.expand_refine _ (hsub.trans sdiff_subset)]
        rfl
      rw [hx,← hpair]
      exact hspace (s/2) g₀ _ (by omega) (by omega) (Nat.div_le_self _ _) (by omega)
        lpNorm_nonneg (place_moment hQ hq hsub (by omega) (b a)).le
    refine (sum_le_sum hl).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (layer_total hd₀ (hb a) _) (by positivity)
  have ht := telescope hQ (n := n) hd₀ (by omega) hD hT hB Φ hΦ hone hv hw hb heq hedge
  rw [← hpair,← hpair] at ht
  refine ht.trans ?_
  let V := ((box (3*n/4)).card:ℝ)
  let Y := exp (-(ω*s))
  have hV : V ≤ W*(1+(s:ℝ))^3 := volume s r
  have hV₀ : 0 ≤ V := Nat.cast_nonneg _
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hsn : (s:ℝ) ≤ 16*(n/16+1:ℕ) := by
    exact_mod_cast (Tree.le_combine s r).trans (show n ≤ 16*(n/16+1) by omega)
  have hs₂ : (s:ℝ) ≤ 4*(s/2:ℕ) := by exact_mod_cast (show s ≤ 4*(s/2) by omega)
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have h₁ : exp (-(d₀*(n/16+1:ℕ))) ≤ Y := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (min_le_left (d₀/16) (ω₁/4)) hs₀
    linarith only [this,mul_le_mul_of_nonneg_left hsn hd₀.le]
  have h₂ : exp (-(ω₁*(s/2:ℕ))) ≤ Y := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have := mul_le_mul_of_nonneg_right (min_le_right (d₀/16) (ω₁/4)) hs₀
    linarith only [this,mul_le_mul_of_nonneg_left hs₂ hω₁.le]
  have hY : 0 ≤ Y := Real.exp_nonneg _
  calc
    _ ≤ V*((2+2*m)*(2*T*(D*Y)))+m*(2*V*(C₁*Y*D)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hD) (by positivity))
        (by positivity)) hV₀) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hC₁.le) hD)
          (by positivity)) hm)
    _ = V*Y*D*((4+4*m)*T+2*m*C₁) := by ring
    _ ≤ V*Y*D*((4+4*m+2*m*C₁)*(1+T)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [mul_nonneg hm hC₁.le,mul_nonneg (mul_nonneg hm hC₁.le) hT,hm]
    _ ≤ (W*(1+(s:ℝ))^3)*Y*D*((4+4*m+2*m*C₁)*(1+T)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hV hY) hD) (by positivity)
    _ = _ := by unfold Y; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback
