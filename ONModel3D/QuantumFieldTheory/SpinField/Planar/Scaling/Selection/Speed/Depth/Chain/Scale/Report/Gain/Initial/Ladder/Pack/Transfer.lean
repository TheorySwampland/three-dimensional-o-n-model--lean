module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Grouped

/-! A uniform error tolerance and a uniform regrouping threshold.
Private coins on inactive tiles need no part of the tolerance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory StatisticalMechanics
open Recovery.Letter (Sensor)
open Recovery.Letter.Change (free)
open Recovery.Layer.Band.Tree (grouped)
open Carrier.Tier (mix)
open UniqueCFT.Report (Law)
open scoped Classical

structure Regroup (ε : ℝ) where
  δ : ℝ
  positive : 0 < δ
  start : ℕ
  large : 3 ≤ start
  result : ∀ g ≥ start, ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L : ℕ} {P : Sensor A c L}, Everywhere P δ → Everywhere (grouped P g) ε

structure Tolerance (ε : ℝ) where
  δ : ℝ
  positive : 0 < δ
  result : ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {c : Site} {L : ℕ} {P Q : Sensor A c L},
    (∀ V, P.Close Q V δ) → Everywhere Q (ε/2) → Everywhere P ε

variable {ε δ : ℝ}

theorem regroup (hε : 0 < ε) : Nonempty (Regroup ε) := by
  obtain ⟨δ,hδ,s,hs,h⟩ := grouped_everywhere hε
  exact ⟨⟨δ,hδ,s,hs,fun g hg {_} _ _ _ {_ _ _} hp => h g hg _ hp⟩⟩

theorem tolerance (hε : 0 < ε) : Nonempty (Tolerance ε) := by
  obtain ⟨δ,hδ,h⟩ := Sensor.stable hε
  exact ⟨⟨δ,hδ,fun hc hp n hn => h (hc _) (hp n hn)⟩⟩

variable {A B : Type} [Fintype A] [Fintype B] {c : Site} {L M : ℕ}
    {P Q : Sensor A c L} {U V : Sensor B c L}

theorem masked_close (hδ : 0 ≤ δ) (h : ∀ V, P.Close Q V δ) (a : Law A) (S : Set Site) :
    ∀ V, (masked P a S).Close (masked Q a S) V δ := by
  intro V v hv i hi
  by_cases ha : i ∈ S
  · simp only [Sensor.distance,masked_in _ _ ha]
    exact h V v hv i hi
  · simp only [Sensor.distance,masked_out _ _ ha,sub_self,abs_zero,Finset.sum_const_zero,integral_zero]
    exact hδ

theorem paired_close (U : Sensor B c L) (h : ∀ V, P.Close Q V δ) :
    ∀ V, (U.pair P).Close (U.pair Q) V δ := by
  intro V v hv i hi
  simp_rw [pair_distance]
  exact h V v hv i hi

variable [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
    [MeasurableSingletonClass B]

theorem Tolerance.left (t : Tolerance ε) (h : ∀ V, P.Close Q V t.δ)
    (hq : Everywhere (Q.pair U) (ε/2)) : Everywhere (P.pair U) ε :=
  (Same.swap U P).everywhere (t.result (paired_close U h) ((Same.swap Q U).everywhere hq))

theorem Tolerance.choice [Nonempty A] [Nonempty B] (t : Tolerance ε)
    (h : ∀ T, P.Close Q T t.δ) (h' : ∀ T, U.Close V T t.δ)
    (S : Set Site) (hq : Everywhere (mix Q V S) (ε/2)) : Everywhere (mix P U S) ε := by
  refine t.result (fun T x hx i hi => ?_) hq
  by_cases hs : i ∈ S
  · have h₀ (σ : SpinConfiguration 2) :
        (mix P U S).distance (mix Q V S) i σ = P.distance Q i σ := by
      rw [Sensor.distance,Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Carrier.Tier.mix_in hs,← sub_mul,abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card B))),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      rw [mul_left_comm,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),mul_one]
    simp_rw [h₀]
    exact h T x hx i hi
  · have h₀ (σ : SpinConfiguration 2) :
        (mix P U S).distance (mix Q V S) i σ = U.distance V i σ := by
      rw [Sensor.distance,Fintype.sum_prod_type,Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Carrier.Tier.mix_out hs,← mul_sub,abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card A))),Finset.sum_const,
        Finset.card_univ,nsmul_eq_mul]
      rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),one_mul]
    simp_rw [h₀]
    exact h' T x hx i hi

omit [MeasurableSingletonClass A] in
theorem Everywhere.cast {e : L = M} (h : Everywhere P ε) : Everywhere (castWidth P e) ε := by
  subst M
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
end
