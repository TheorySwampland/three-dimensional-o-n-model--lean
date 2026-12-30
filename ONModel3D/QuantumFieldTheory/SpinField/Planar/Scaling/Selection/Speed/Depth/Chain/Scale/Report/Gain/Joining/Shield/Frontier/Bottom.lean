module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Survey
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Positivity

/-! At the first visit to the bottom level, keep
every deep factor and discard only the limited set above the tilt.
The reference estimate then pays the entire comparison constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

variable {T Ω : Type} [MeasurableSpace Ω] {L : Layout T}
    {I O S : Finset T} {e : T} {b : ℕ} {μ ν : Measure Ω}
    {J g : T → Ω → ℝ} {f : Ω → ℝ} {q C ε B : ℝ}

theorem enough_depth (hq : 0 < q) (hu : q < 1) (hC : 0 < C) (M W V : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, n < M + 2*W*k → C*q^(4*(k-V)) ≤ q^(2*k) := by
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hC) hu
  have hc : C*q^t ≤ 1 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp ht).le
  refine ⟨M+2*W*(2*V+t), fun n hn k hk => ?_⟩
  have hk' : 2*V+t < k := by
    by_contra! ha
    exact (not_lt_of_ge hn) (hk.trans_le (Nat.add_le_add_left (Nat.mul_le_mul_left _ ha) M))
  calc
    _ ≤ C*q^(t+2*k) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq.le hu.le (by omega)) hC.le
    _ ≤ _ := by
      rw [pow_add,← mul_assoc]
      exact mul_le_of_le_one_left (by positivity) hc

variable {X : Survey T Ω} {V : ℕ} [IsFiniteMeasure ν]

theorem Reserve.bottom (h : Reserve L μ ν q C V) (hd : Deep X L μ ν ε q)
    (hj : ∀ i, Bounded (X.hit i)) (hb : Batch L b I) (he : e ∈ I)
    (ht : L.last < L.level e)
    (hg : ∀ i ∈ I, g i = X.hit i ∨ Good X L μ ν ε i (g i)) :
    moment μ g I ≤ q^(2*I.card) := by
  let S := I.filter fun i => ¬ L.level i < L.pivot
  have hs : S ⊆ I := filter_subset _ _
  have hu : ∀ i ∈ I, Bounded (g i) := by
    intro i hi
    rcases hg i hi with hx | hx
    · exact hx.symm ▸ hj i
    exact hx.bounded
  have hs' := bounded_reading (I := S) (fun i hi => hu i (hs hi))
  have hl : I.card - V ≤ S.card := by
    have hc := I.card_filter_add_card_filter_not (fun i => L.level i < L.pivot)
    have hv := h.few I
    unfold S
    omega
  refine (h.compare _ (bounded_reading hu)).trans
    ((mul_le_mul_of_nonneg_left ?_ h.nonneg).trans (h.late _ (hb.length he ht)))
  calc
    _ ≤ moment ν g S := integral_mono_of_nonneg
      (.of_forall (bounded_reading hu).lower) (hs'.integrable ν) (.of_forall (reading_anti hu hs))
    _ ≤ q^(4*S.card) := hd S (hb.split.mono hs)
      (fun i hi => not_lt.mp (mem_filter.mp hi).2) g (fun i hi => hg i (hs hi))
    _ ≤ q^(4*(I.card-V)) := pow_le_pow_of_le_one h.gain.le h.unit (Nat.mul_le_mul_left _ hl)

theorem Reserve.done (h : Reserve L μ ν q C V) (hd : Deep X L μ ν ε q)
    (hj : ∀ i, Bounded (X.hit i)) (hb : Batch L b (I ∪ O)) (hio : Disjoint I O)
    (he : e ∈ I) (ht : L.last < L.level e) (hg : ∀ i ∈ O, Good X L μ ν ε i (g i)) :
    mixed μ X.hit g I O ≤ q^(I.card+2*O.card) := by
  rw [mixed_union _ _ _ hio]
  refine (h.bottom hd hj hb (mem_union_left _ he) ht ?_).trans ?_
  · intro i hi
    by_cases hi' : i ∈ I
    · exact Or.inl (ite_eq_left hi')
    rw [ite_eq_right hi']
    exact Or.inr (hg i ((mem_union.mp hi).resolve_left hi'))
  rw [card_union_of_disjoint hio]
  exact pow_le_pow_of_le_one h.gain.le h.unit (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
