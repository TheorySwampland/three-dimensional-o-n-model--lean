module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import Mathlib.Tactic.Positivity

/-! One simultaneous rate controls the centered sum of all retained increments on a common panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward

open Finset MeasureTheory Reference NonGaussian
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine grouped)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (Hilbert positive)
open Chain.Scale.Report (distance)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Tier (Route average Respects)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent)
open Actual.Update.Ring (Step Physical)
open Real (exp log)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η ε κ : ℝ} {A : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A}

variable {q z : Letters A} {hc : Meet.Mixing.Interior K}
    {hq : ∀ S x, 0 < entries q S x} {H : Layers A}
    {t M N : ℕ} {e c C : ℝ}

omit [Nonempty A] in
theorem tail (hM : 1 ≤ M) (hc₀ : 0 < c) (hC : 0 ≤ C)
    (h : ∀ i ∈ range (t-1), Decays z (2*M) c C (Field.raw hc hq (i+1) H)) :
    ∃ a : ℝ, ∀ N : ℕ, NormLE z (2*M) (((t-1:ℕ):ℝ)*C*exp (-(c*N)))
      (summed z (∑ i ∈ range (t-1), Field.source hc hq z (i+1) H) +
        a • (Hilbert.tests z).one -
        ∑ i ∈ Ico 1 t, (Hilbert.tests z).expand (box N) (potential hc hq N i H)) := by
  choose! a ha using fun i hi => Field.increment_tail hM hc₀ (h i hi)
  have hh (i) (hi : i ∈ range (t-1)) :
      Decays z (2*M) c (C+C) (Field.source hc hq z (i+1) H) :=
    Tier.zeroMean_decays (by omega) (h i hi)
  refine ⟨∑ i ∈ range (t-1), a i,fun N => ?_⟩
  rw [summed_sum (D := fun _ => C+C) hh hc₀ hM,sum_Ico_eq_sum_range]
  have hu (i) (hi : i ∈ range (t-1)) :
      NormLE z (2*M) (C*exp (-(c*N)))
        (summed z (Field.source hc hq z (i+1) H) + a i • (Hilbert.tests z).one -
          (Hilbert.tests z).expand (box N) (potential hc hq N (1+i) H)) := by
    rw [Nat.add_comm 1 i]
    exact (ha i hi N).mono (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_succ N)) hc₀.le))) hC)
  have ht := NormLE.sum (range (t-1)) (by omega) hu
  rw [card_range,← mul_assoc,sum_sub_distrib,sum_add_distrib,← Finset.sum_smul] at ht
  exact ht

theorem simultaneous (h : Physical ν η) (m t M : ℕ) (hM : 1 ≤ M) (he : 0 < e) :
    ∃ c > (0:ℝ), ∃ C ≥ (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A}
      (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x),
      (∀ S x, 0 < entries z S x) → ∀ {H : Layers A}, Step ν hc q z η →
      Decays q (Clip.order t (2*M)) e 1 H →
      ∃ a : ℝ, ∀ N : ℕ, NormLE z (2*M) (C*exp (-(c*N)))
        (summed z (∑ i ∈ range (t-1), Field.source hc hq z (i+1) H) +
          a • (Hilbert.tests z).one -
          ∑ i ∈ Ico 1 t, (Hilbert.tests z).expand (box N) (potential hc hq N i H)) := by
  choose c hc C hC hr using fun i => Field.result h m i (2*M) (by omega) he zero_lt_one
  let S := range (t+1)
  have hS : S.Nonempty := ⟨0,mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨r,_,hmin⟩ := exists_min_image S c hS
  obtain ⟨s,_,hmax⟩ := exists_max_image S C hS
  refine ⟨c r,hc r,((t-1:ℕ):ℝ)*C s,mul_nonneg (Nat.cast_nonneg _) (hC s).le,?_⟩
  intro A _ _ _ _ q z K hi hq hz H hs hH
  refine tail hM (hc r) (hC s).le fun i hi' => ?_
  have hw : i+1 ∈ S := mem_range.mpr (by have := mem_range.mp hi'; omega)
  have ho : Ring.input (i+1) (2*M) ≤ Clip.order t (2*M) :=
    (le_sup (f := fun i => Ring.input i (2*M)) hw).trans (le_max_right _ _)
  exact (hr (i+1) hi hq hz hs (hH.mono ho le_rfl le_rfl)).mono le_rfl (hmin _ hw) (hmax _ hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Forward
end
