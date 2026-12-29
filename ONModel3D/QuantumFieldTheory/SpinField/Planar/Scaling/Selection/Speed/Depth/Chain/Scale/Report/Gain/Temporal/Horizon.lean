module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Terminal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single logarithmic time horizon with as much spatial room
as needed for an internal and external decomposition. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Filter MeasureTheory Reference NonGaussian
open Meet.Reading
open Meet.Clipping (direct)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem horizon {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L₀ : ℕ, ∀ N₀ : ℕ, ∃ C₀ > (0:ℝ), ∀ H : ℝ, 1 ≤ H →
      ∃ δ > (0:ℝ), δ ≤ 1 ∧ ∀ d : ℝ, 0 < d → d ≤ δ →
      ∃ t : ℕ, 0 < t ∧ (t:ℝ) ≤ C₀ * (1-Real.log d) ∧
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
  obtain ⟨η,hη,L₀,ht⟩ := terminal hν
  refine ⟨η,hη,L₀,fun N₀ => ?_⟩
  obtain ⟨C₀,hC₀,ht⟩ := ht (N₀+1)
  refine ⟨C₀,hC₀,fun H hH => ?_⟩
  obtain ⟨δ,hδ,hδ',hmargin⟩ := margin hH
  refine ⟨δ,hδ,hδ',fun d hd hsmall => ?_⟩
  have hd' := hsmall.trans hδ'
  obtain ⟨t,ht₀,ht',ht⟩ := ht d hd hd'
  refine ⟨t,ht₀,ht',fun N => ?_⟩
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
