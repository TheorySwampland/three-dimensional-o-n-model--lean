module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Far.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Obtain an exponential error for arbitrary formal inputs, with polynomial dependence on the input amplitude and linear dependence on the ordinary test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far

open Finset Reference PowerSeries WordJet Filter MeasureTheory NonGaussian
open Actual Actual.Update
open Actual.Ancestor.Marginal (energySeries)
open Actual.Ancestor.Marginal.Grade (quotient)
open Actual.Update.Power (Pair)
open Recovery.Layer.Band.Tree (combine le_combine)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays energy)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Potential.Posterior (norm_scale norm_sum crop Envelope tableAt channel)
open Actual.Reverse (normAt)
open Backward (covariance)
open Actual.Jet (curve)
open Real (exp)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m N n r d s k j u : ℕ} {δ D E ρ : ℝ}
    {q z : Letters A} {K : Channel (width m) A}
    (hc : Meet.Mixing.Interior K) (hq : ∀ S x, 0 < entries q S x)
    (y : ℕ → Pair A u)

def fee (j : ℕ) := ((j:ℝ)+1)*(((j:ℝ)+1)*(((j:ℝ)+1)*(reserve j * price j)))

theorem fee_pos (j : ℕ) : 0 < fee j := by
  have h := reserve_pos j
  have h' := price_pos j
  unfold fee
  positivity

set_option maxHeartbeats 1800000 in
theorem guard_wide (B₀ : ℕ) {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m j k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {u : ℕ} {y : ℕ → Pair A u} {D E : ℝ},
      Ring.Step ν hc q z (display hν).choose → 1 ≤ D → 0 < E →
      (∀ i < j, Decays q (order j k) δ D (y i).1) →
      ∀ {N n : ℕ}, s ≤ N → N ≤ B₀*s → ∀ hn : n ≤ N, margin j*n ≤ s →
      ∀ {G : Word A (combine N m) → Direction} {f : Word A n → Direction},
      (∀ i ≤ j, Away m N s (fun x => coeff i (G x))) →
      Potential.Posterior.Envelope q j (order j k) D G →
      Potential.Posterior.Envelope q j (order j k) E f →
      Potential.Posterior.Envelope z j k (fee j * (D^(j+1)*E*exp (-(ρ*s))))
        (covariance hc hq y N G (crop (hn.trans (le_combine ..)) f)) := by
  obtain ⟨ρ,hρ,h⟩ := common_wide B₀ hν m j k hk hd
  refine ⟨ρ,hρ,?_⟩
  filter_upwards [h] with s hs A _ _ _ _ p q K hK hp hq u y D E ht hD hE hH
    N n hl hN hn hr G f hg hG hf d hdj
  have hD' := zero_lt_one.trans_le hD
  have hprice := price_pos j
  have hres := reserve_pos j
  let B := price j * (D^(j+1)*E*exp (-(ρ*s)))
  have hB : 0 < B := by unfold B; positivity
  have he : fee j * (D^(j+1)*E*exp (-(ρ*s))) =
      ((j:ℝ)+1)*(((j:ℝ)+1)*(((j:ℝ)+1)*(reserve j*B))) := by
    simp only [B,fee,mul_assoc]
  rw [covariance_eq hK hp y hn G f d,he]
  refine uniform_sum hk hdj (by positivity) _ fun a ha => ?_
  refine uniform_sum hk ((Nat.sub_le _ _).trans hdj) (by positivity) _ fun b hb => ?_
  let l := d-a-b
  have hl' : l ≤ j := (Nat.sub_le ..).trans ((Nat.sub_le ..).trans hdj)
  rw [real_eq]
  refine uniform_sum hk hl' (by positivity) _ fun e he => ?_
  refine (norm_sum q hk _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (enough hl') hB.le))
  rw [payment,sum_mul]
  refine sum_le_sum fun t _ => ?_
  have hsize := size_one l t
  have h₁ := curve_cost y (show 0 < order j k from lt_of_lt_of_le (by decide : 0 < 2)
    (order_two _ _)) hD (fun i hi => hH i (hi.trans_le hl')) t
  have h₂ := hs hK hp hq ht (one_le_mul_of_one_le_of_one_le hsize hD) hE h₁ hl hN hn hr
    (hg a (ha.trans hdj)) ((hG a (ha.trans hdj)).trans (le_mul_of_one_le_left hD'.le hsize))
    (hf b (hb.trans ((Nat.sub_le ..).trans hdj))) e (he.trans hl')
  rw [norm_scale q hk]
  refine (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)).trans_eq ?_
  unfold B
  rw [mul_pow]
  ring

theorem guard {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν) (m j k : ℕ) (hk : 0 < k) (hd : 0 < δ) :
    ∃ ρ > (0:ℝ), ∀ᶠ s : ℕ in atTop,
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hq : ∀ S x, 0 < entries q S x) (_hz : ∀ S x, 0 < entries z S x)
      {u : ℕ} {y : ℕ → Pair A u} {D E : ℝ},
      Ring.Step ν hc q z (display hν).choose → 1 ≤ D → 0 < E →
      (∀ i < j, Decays q (order j k) δ D (y i).1) →
      ∀ {N n : ℕ}, s ≤ N → N ≤ 16*s → ∀ hn : n ≤ N, margin j*n ≤ s →
      ∀ {G : Word A (combine N m) → Direction} {f : Word A n → Direction},
      (∀ i ≤ j, Away m N s (fun x => coeff i (G x))) →
      Potential.Posterior.Envelope q j (order j k) D G →
      Potential.Posterior.Envelope q j (order j k) E f →
      Potential.Posterior.Envelope z j k (fee j * (D^(j+1)*E*exp (-(ρ*s))))
        (covariance hc hq y N G (crop (hn.trans (le_combine ..)) f)) :=
  guard_wide 16 hν m j k hk hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Far
end
