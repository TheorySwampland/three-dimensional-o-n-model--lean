module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Barrier
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the common-flip correlation inequality to limits of physical readings. A separated stationary law pays an additive error at the prescribed power instead. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Critical Finset Filter MeasureTheory NonGaussian Reference StatisticalMechanics Meet
open Meet.Reading (project record)
open Recovery.Letter (Sensor Word)
open Reflect.Readout (Reads Separated Represents flag)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

theorem read_correlation : ∃ γ : ℝ, 2 < γ ∧ γ < 3 ∧ ∀ p : ℕ, 2 ≤ p → ∃ C : ℝ, 1 ≤ C ∧
    ∀ (ν : ProbabilityMeasure Ω), IsFreeBoundaryState betaChi ν →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] (q : Letters A)
        (e : A ≃ A), ReadLimit ν e q →
        ∀ (n m N : ℕ), 1 ≤ n → n ≤ m → ∀ (hN : box n ⊆ box N) (Γ : Set (↥(box n) → A)),
          (∀ y, (fun i => e (y i)) ∈ Γ ↔ y ∈ Γ) → ∀ O : Set (Word A N),
          ReadsOn (fun i => ¬ i.val ∈ box m) (fun y => if y ∈ O then 1 else 0) →
          chance q (box N) ({y | project hN y ∈ Γ} ∩ O) ≤
            2 * chance q (box n) Γ * chance q (box N) O +
              C * ((2*(n:ℝ)+1)/(2*(m:ℝ)+1))^γ * chance q (box N) O^(1-1/(p:ℝ)) := by
  obtain ⟨γ,hγ,hγ',h⟩ := chance_correlation
  refine ⟨γ,hγ,hγ',fun p hp => ?_⟩
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨C,hC,?_⟩
  intro ν hν A _ _ _ q e hq n m N hn hnm hN Γ hΓ O hO
  obtain ⟨l,hl,ha,hr⟩ := hq
  have h₁ := ha.probability (box n) Γ
  have h₂ := ha.probability (box N) O
  have h₃ := ha.probability (box N) ({y | project hN y ∈ Γ} ∩ O)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast one_le_two.trans hp
  have he : 0 ≤ 1-1/(p:ℝ) :=
    sub_nonneg.mpr (div_le_self zero_le_one hp')
  have h₄ := ((h₁.const_mul 2).mul h₂).add
    ((h₂.rpow_const (Or.inr he)).const_mul (C * ((2*(n:ℝ)+1)/(2*(m:ℝ)+1))^γ))
  refine le_of_tendsto_of_tendsto h₃ h₄ (hr.mono fun x hx => ?_)
  obtain ⟨c,L,P,he,hx⟩ := hx.sensor
  exact hc ν hν x P e he hx n m N hn hnm hN Γ hΓ O hO

theorem stationary_correlation {A : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {p : Letters A} {n m N : ℕ} {d c J : ℝ}
    (h : Separated p d c J) (hn : (n:ℝ)+1 ≤ d^c*m) (hN : box n ⊆ box N)
    (Γ : Set (Word A n)) (O : Set (Word A N))
    (hO : ReadsOn (fun i : ↥(box N) => ¬ i.val ∈ box m) (fun y => if y ∈ O then 1 else 0)) :
    chance p (box N) ({y | project hN y ∈ Γ} ∩ O) ≤
      2 * chance p (box n) Γ * chance p (box N) O + d^J := by
  let f (w : Site → A) := flag Γ ((box n).restrict w)
  let g (w : Site → A) := flag O ((box N).restrict w)
  have hf : Reads (box n) f := by
    refine ⟨?_,fun _ => by unfold f flag; split <;> simp,fun _ => by unfold f flag; split <;> simp⟩
    intro x y he
    exact congrArg (flag Γ) (funext fun i => he i.val i.property)
  have hg : Reads (box N \ box m) g := by
    refine ⟨?_,fun _ => by unfold g flag; split <;> simp,fun _ => by unfold g flag; split <;> simp⟩
    exact fun _ _ he => hO _ _ fun i hi => he _ (mem_sdiff.mpr ⟨i.property,hi⟩)
  have hf₀ : Represents (flag Γ) f := fun _ => rfl
  have hf' : Represents (flag {y | project hN y ∈ Γ}) f := fun _ => rfl
  have hg' : Represents (flag O) g := fun _ => rfl
  rw [(hf'.inter hg').chance_eq,hf₀.chance_eq,hg'.chance_eq]
  exact h.center hf hg disjoint_sdiff.symm hn

theorem stationary_radius {n r J : ℕ} {d y C : ℝ} (hd : 0 < d) (hn : 1 ≤ n)
    (hnr : n ≤ r) (hlog : (2*(n:ℝ)+1)^3 ≤ C*(1-Real.log d)^J)
    (hr : d^(-y) ≤ 2*(r:ℝ)+1) (ha : 3*C*(1-Real.log d)^J*d^(y/2) ≤ 1) :
    (n:ℝ)+1 ≤ d^(y/2)*r := by
  have hh : 1 ≤ (r:ℝ) := by exact_mod_cast hn.trans hnr
  have h₁ : (n:ℝ)+1 ≤ C*(1-Real.log d)^J := by
    apply le_trans _ hlog
    have hu : 1 ≤ 2*(n:ℝ)+1 := le_add_of_nonneg_left (by positivity)
    have h := pow_le_pow_right₀ hu (show 1 ≤ 3 by decide)
    rw [pow_one] at h
    linarith only [h,Nat.cast_nonneg (α := ℝ) n]
  have h₂ : ((n:ℝ)+1)*d^(y/2) ≤ 1/3 := by
    have h := mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hd.le (y/2))
    linarith only [h,ha]
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hd (y/2))).mp
  have h₃ := mul_le_mul_of_nonneg_left (show d^(-y) ≤ 3*(r:ℝ) by linarith only [hr,hh])
    (Real.rpow_nonneg hd.le y)
  rw [← Real.rpow_add hd,add_neg_cancel,Real.rpow_zero] at h₃
  rw [mul_right_comm,← Real.rpow_add hd,add_halves]
  linarith only [h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
