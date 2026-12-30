module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Noise
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Uniform control of the mixed estimate under changes of the two
channels. Only the worst of their two row errors enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset MeasureTheory StatisticalMechanics
open Recovery.Layer.Match
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor)
open UniqueCFT.Report (Law)
open scoped Classical

variable {F B Z : Type} [Fintype F] [Fintype B] [Fintype Z] {L : ℕ} {d δ : ℝ}

theorem pair_error (p p' : Law B) (q q' : Law Z) :
    Draw.variation (p.pair q) (p'.pair q') ≤ Draw.variation p p' + Draw.variation q q' := by
  refine (Draw.variation_triangle _ (p'.pair q) _).trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · rw [Draw.variation,Fintype.sum_prod_type]
    simp only [Law.pair,← sub_mul,abs_mul,abs_of_pos (q.positive _),← mul_sum,q.total,mul_one,Draw.variation]
  · rw [Draw.variation,Fintype.sum_prod_type_right]
    simp only [Law.pair,← mul_sub,abs_mul,abs_of_pos (p'.positive _),← sum_mul,p'.total,one_mul,Draw.variation]

theorem pair_distance (P : Sensor F 0 L) {K K' : F → Law B} {H H' : F → Law Z}
    (h : ∀ w, Draw.variation (K' w) (K w) + Draw.variation (H' w) (H w) ≤ d) :
    ∀ i σ, (pair P K' H').distance (pair P K H) i σ ≤ d := by
  intro i σ
  let level (U : F → Law B) (V : F → Law Z) : Ladder.Level F (B × Z) := {
    prob := fun w => ((U w).pair (V w)).mass
    nonneg := fun w x => (((U w).pair (V w)).positive x).le
    total := fun w => ((U w).pair (V w)).total
    reached := fun x => ⟨(P.read σ i).nonempty.some,Law.positive _ x⟩ }
  exact Ladder.through_distance P (κ := fun _ => level K' H') (μ := fun _ => level K H) (i := i)
    (fun w => (pair_error (K' w) (K w) (H' w) (H w)).trans (h w)) σ

theorem same_distance (P : Sensor F 0 L) (hd : 0 ≤ d) : ∀ i σ, P.distance P i σ ≤ d :=
  fun i σ => by simpa only [Sensor.distance,sub_self,abs_zero,sum_const_zero] using hd

/-- A row error d preserves the local estimate at precision δ. -/
def Allows (δ d : ℝ) : Prop :=
  ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {L n : ℕ}
    {P Q : Sensor A 0 L}, (∀ i σ, P.distance Q i σ ≤ d) →
      Q.Small n (domain n) (δ/2) → P.Small n (domain n) δ

theorem allows (hδ : 0 < δ) : ∃ d > (0:ℝ), Allows δ d := by
  obtain ⟨d,hd,h⟩ := Recovery.Letter.Sensor.stable hδ
  refine ⟨d,hd,?_⟩
  intro A _ _ _ L n P Q hP hQ
  refine h ?_ hQ
  intro v _ i _
  refine (integral_mono ((P.distance_test Q i).integrable _) (integrable_const d) (hP i)).trans_eq ?_
  simp only [integral_const,probReal_univ,one_smul]

variable [Nonempty B] [Nonempty Z] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]

theorem Allows.masks {P P' : Sensor B 0 L} {Q Q' : Sensor Z 0 L} (h : Allows δ d)
    (hp : ∀ i σ, P'.distance P i σ ≤ d) (hq : ∀ i σ, Q'.distance Q i σ ≤ d)
    (hm : Masks P Q (δ/2)) : Masks P' Q' δ := by
  intro S n hn
  refine h (fun i σ => ?_) (hm S n hn)
  by_cases hi : i ∈ S
  · have hz : (0:ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
    refine le_trans (le_of_eq ?_) (hp i σ)
    rw [Sensor.distance,Fintype.sum_prod_type,Sensor.distance]
    refine sum_congr rfl fun b _ => ?_
    simp only [mix_in hi,← sub_mul,abs_mul,abs_of_pos (inv_pos.mpr hz),sum_const,card_univ,nsmul_eq_mul]
    field_simp
  · have hb : (0:ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
    refine le_trans (le_of_eq ?_) (hq i σ)
    rw [Sensor.distance,Fintype.sum_prod_type_right,Sensor.distance]
    refine sum_congr rfl fun z _ => ?_
    simp only [mix_out hi,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hb),sum_const,card_univ,nsmul_eq_mul]
    field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
