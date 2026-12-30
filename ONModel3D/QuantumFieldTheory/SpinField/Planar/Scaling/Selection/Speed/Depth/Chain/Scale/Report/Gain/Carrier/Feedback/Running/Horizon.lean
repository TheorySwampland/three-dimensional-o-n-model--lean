module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Signed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Start
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Cost
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A logarithmic terminal time tending to infinity is needed to
pass every fixed detector row to its limit. The numerical bound
for the empty test radius forces this growth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference NonGaussian
open Meet.Reading
open Meet.Clipping (direct)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

private theorem length_floor {k N₀ : ℕ} {d C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hC : 1 ≤ C)
    (h : Real.sqrt (C * Real.sqrt (1 / 2 ^ k) *
      (2*d^(-(N₀:ℝ))) * (2*d^(-(N₀:ℝ)))) ≤ d^2) : 1-Real.log d ≤ ((k+1:ℕ):ℝ) := by
  let u : ℝ := 1/2^k
  have hu : 0 < u := by unfold u; positivity
  have hu' : u ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ one_le_two)
  have hB : 1 ≤ 2*d^(-(N₀:ℝ)) := one_le_mul_of_one_le_of_one_le one_le_two
    (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd' (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hu₂ : u^2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right hu.le hu'
  have h₁ : u ≤ d^2 := by
    refine le_trans (Real.le_sqrt_of_sq_le ?_) h
    refine hu₂.trans ((Real.le_sqrt_of_sq_le hu₂).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hB)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hB)
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hC
  have h₂ := Real.log_le_log hu (h₁.trans (show d^2 ≤ d by
    rw [sq]; exact mul_le_of_le_one_right hd.le hd'))
  rw [show u = 1/2^k from rfl,Real.log_div one_ne_zero (pow_pos two_pos _).ne',
    Real.log_one,Real.log_pow] at h₂
  push_cast
  have h₃ : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (two_pos : (0:ℝ)<2)]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)]

private theorem growing_terminal {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∃ t : ℕ, 0 < t ∧ 1-Real.log d ≤ (t:ℝ) ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, ∃ h : N ≤ s, N+16 ≤ s ∧
        (s:ℝ) ≤ C₀ * (1 + (N:ℝ) + (1 - Real.log d)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {r J a : ℕ} {K : Channel (width r) A} {κ ε : ℝ} {q : ℕ → Letters A} {p : Letters A}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
        (f : Word A N → ℝ), (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
        Realized ν hc (q 0) ε L₀ t → (∀ j < t, K.push (q j) = q (j+1)) →
        Lower p κ → 0 < J → distance (2*J) a p (q t) ≤ d →
        (∀ x, |f x| ≤ d^(-(N₀:ℝ))) →
        |direct (record p (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| ≤
          4 * ((1+(N:ℝ))^2*d^2) + Variation.cost κ J a N₀ s d := by
  obtain ⟨C,hC,hdec⟩ := decay hν
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.mp hdec
  obtain ⟨η,C',c,hη,hC',hc,hsp⟩ := Spatial.approximation hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  have hlarge : 0 < max C 1 := hC.trans_le (le_max_left _ _)
  obtain ⟨C₀,hC₀,hcost⟩ := cost hlarge hC' hc N₀ 2
  refine ⟨C₀,hC₀,fun d hd hd' => ?_⟩
  obtain ⟨k,hk,hall⟩ := hcost d hd hd'
  obtain ⟨s,_,_,hfee⟩ := hall 0
  simp only [Nat.cast_zero,zero_add,add_zero,sub_zero,one_pow,one_mul] at hfee
  have hfloor := length_floor (k := k) (N₀ := N₀) hd hd' (le_max_right C 1)
    ((le_add_of_nonneg_right (by positivity)).trans hfee)
  refine ⟨k+1,Nat.succ_pos _,hfloor,hk,fun N => ?_⟩
  obtain ⟨s,hs,hsize,hfee⟩ := hall N
  have h : N ≤ s := by omega
  refine ⟨s,h,hs,hsize,?_⟩
  intro A _ _ _ _ r J a K κ ε q p hc hκ hq f ho hr hε hreal hstep hp hJ ha hf
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : BorelSpace A := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  unfold Realized at hreal
  obtain ⟨⟨L,hL,P,hP⟩,hv⟩ := hreal
  let B := 2 * d^(-(N₀:ℝ))
  have hB : 0 ≤ B := by unfold B; positivity
  let hpos := fun j => positive (hq j) hκ
  let f₀ := fun x => f x - Meet.Mixing.mean (q 0) (box N) f
  obtain ⟨hzero,hb⟩ := center (hpos 0) f hf
  have hu := hL₀ L hL P hP hc ho hr hpos hstep f₀ hB hb hzero
  have hu' := hu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.sqrt_nonneg _)) hB) hB)
  have hl := hsp hc hκ hq h f₀ hstep hB hb hε (fun i hi _ => hv i hi s (by omega))
  let G := Spatial.tower hpos ((Hilbert.tests (q 0)).expand (box N) f₀) (k+1) hstep
  let Y := (Hilbert.tests (q (k+1))).expand (box s) (Spatial.clipped hc hκ hq h f₀ (k+1))
  have hY : ‖Y‖ ≤ (1 + (N:ℝ))^2 * d^2 := by
    calc
      _ = ‖G - (G - Y)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖G‖ + ‖G - Y‖ := norm_sub_le _ _
      _ ≤ _ := (add_le_add (Real.le_sqrt_of_sq_le hu') hl).trans hfee
  have hsup : ∀ x, |Spatial.clipped hc hκ hq h f₀ (k+1) x| ≤ B :=
    Variation.bound hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
      (Meet.Terminal.support hc s) (fun x => f₀ (Meet.Reading.project (Critical.Cut.box_subset h) x))
      (fun _ => hb _) (k+1)
  rw [← clipped_direct_sub_const hc hκ hq h f (Meet.Mixing.mean (q 0) (box N) f)]
  exact (signed hκ hd hp (hq (k+1)) hJ ha _ hsup).trans
    (add_le_add (mul_le_mul_of_nonneg_left hY (by norm_num)) le_rfl)

theorem growing_horizon {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ H : ℝ, 1 ≤ H →
      ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ t : ℕ, 0 < t ∧ 1-Real.log d ≤ (t:ℝ) ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
      ∀ N : ℕ, ∃ s : ℕ, ∃ h : N ≤ s, N+16 ≤ s ∧
        H * (1 + (N:ℝ) + (1 - Real.log d)) ≤ s ∧
        (s:ℝ) ≤ C₀ * (H+3) * (1 + (N:ℝ) + (1 - Real.log d)) ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {r J a : ℕ} {K : Channel (width r) A} {κ ε : ℝ} {q : ℕ → Letters A} {p : Letters A}
        (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (q j) κ)
        (f : Word A N → ℝ), (0:Site) ∉ K.cell → 0 < r → ε ≤ η →
        Realized ν hc (q 0) ε L₀ t → (∀ j < t, K.push (q j) = q (j+1)) →
        Lower p κ → 0 < J → distance (2*J) a p (q t) ≤ d →
        (∀ x, |f x| ≤ d^(-(N₀:ℝ))) →
        |direct (record p (q t) (box s)) (Spatial.clipped hc hκ hq h f t)| ≤
          4 * ((1+(N:ℝ))^2*d^2) + Variation.cost κ J a N₀ s d := by
  obtain ⟨η,hη,L₀,ht⟩ := growing_terminal hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,ht⟩ := ht (N₀+1)
  refine ⟨C₀,hC₀,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hδ',hmargin⟩ := margin hH
  refine ⟨δ,hδ,hδ',fun d hd hsmall => ?_⟩
  have hd' := hsmall.trans hδ'
  obtain ⟨t,ht₀,hlo',ht',ht⟩ := ht d hd hd'
  refine ⟨t,ht₀,hlo',ht',fun N => ?_⟩
  obtain ⟨M,hNM,hlo,hhi,hfee⟩ := hmargin d hd hsmall N
  obtain ⟨s,hMs,hs,hsize,hend⟩ := ht M
  refine ⟨s,hNM.trans hMs,by omega,hlo.trans (Nat.cast_le.mpr hMs),?_,?_⟩
  · rw [mul_assoc]
    exact hsize.trans (mul_le_mul_of_nonneg_left hhi hC₀.le)
  intro A _ _ _ _ r J a K κ ε q p hc hκ hq f ho hr hε hv hk hp hJ ha hf
  have hsup (w : Word A M) : |d⁻¹ * f (Tree.extract hNM w)| ≤ d^(-((N₀+1:ℕ):ℝ)) := by
    rw [abs_mul,abs_of_pos (inv_pos.mpr hd),Nat.cast_add,Nat.cast_one,
      show -((N₀:ℝ)+1) = -1 + -(N₀:ℝ) by ring,Real.rpow_add hd,Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (hf _) (inv_nonneg.mpr hd.le)
  have he := hend hc hκ hq _ ho hr hε hv hk hp hJ ha hsup
  rw [scale_direct hc hκ hq hNM hMs f,abs_mul,abs_of_pos (inv_pos.mpr hd)] at he
  have hu := mul_le_mul_of_nonneg_left he hd.le
  rw [mul_inv_cancel_left₀ hd.ne',mul_add] at hu
  refine hu.trans (add_le_add ?_ (scale_cost κ J a N₀ s hd hd'))
  calc
    _ = 4 * ((d * (1+(M:ℝ))^2)*d^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfee (sq_nonneg _))
      (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
