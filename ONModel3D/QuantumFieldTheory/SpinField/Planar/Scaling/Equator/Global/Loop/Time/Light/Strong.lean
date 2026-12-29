module

public import UniqueCFT.Entropy.Contact.Triple
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Recovery along an arbitrary filter

Only three real scalars are needed for each product test. A single
sequence recovers all tests inside any frequently occurring event.
This permits nested choices of the physical scale, box and bit depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B P Q X : VonNeumannAlgebra H}
    {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}

def Strong (l : Filter ι) (ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ)
    (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  ∀ x ∈ trialSet Ω A B, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in l, ∃ y ∈ matrixSet (ρ i), dist x y < ε

theorem Strong.mono (h : Strong l ρ Ω A B) (hp : P ≤ A) (hq : Q ≤ B) :
    Strong l ρ Ω P Q := by
  rintro _ ⟨u,rfl⟩
  exact h _ ⟨u.enlarge hp hq,rfl⟩

theorem Strong.of_approx {S T : ℕ → VonNeumannAlgebra H}
    (h : ∀ k, Strong l ρ Ω (S k) (T k))
    (ha : ∀ x ∈ trialSet Ω A B, ∃ y : ℕ → ℝ × ℝ × ℝ,
      (∀ k, y k ∈ trialSet Ω (S k) (T k)) ∧ Tendsto y atTop (𝓝 x)) :
    Strong l ρ Ω A B := by
  intro x hx ε hε
  obtain ⟨y,hy,ht⟩ := ha x hx
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp ht _ (half_pos hε)).exists
  rw [dist_comm] at hk
  filter_upwards [h k _ (hy k) _ (half_pos hε)] with i hi
  obtain ⟨z,hz,hd⟩ := hi
  exact ⟨z,hz,(dist_triangle _ (y k) _).trans_lt
    (by simpa only [add_halves] using add_lt_add hk hd)⟩

theorem Strong.of_left {S : ℕ → VonNeumannAlgebra H} (hi : Inner Ω S A)
    (hd : Apart A B) (h : ∀ i, Strong l ρ Ω (S i) B) :
    Strong l ρ Ω A B :=
  Strong.of_approx (T := fun _ => B) h fun _ => trialSet_approx_left hi hd

theorem Strong.of_right {T : ℕ → VonNeumannAlgebra H} (hi : Inner Ω T B)
    (h : ∀ i, Strong l ρ Ω A (T i)) : Strong l ρ Ω A B :=
  Strong.of_approx (S := fun _ => A) h fun _ => trialSet_approx_right hi

open Metric TopologicalSpace

theorem Strong.extract (h : Strong l ρ Ω A B) {g : ι → Prop} (hg : ∃ᶠ i in l, g i) :
    ∃ v : ℕ → ι, (∀ n, g (v n)) ∧ InnerTrials (fun n => ρ (v n)) Ω A B := by
  classical
  let S := trialSet Ω A B
  have hs : S.Nonempty := range_nonempty _
  let _ : Nonempty S := hs.to_subtype
  let z := denseSeq S
  let δ (n : ℕ) := 1/((n:ℝ)+1)
  have hp (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have he (n : ℕ) : ∃ i, g i ∧ ∀ j ∈ Finset.range n,
      ∃ y ∈ matrixSet (ρ i), dist (z j).val y < δ n := by
    apply Frequently.exists
    exact hg.and_eventually ((eventually_all_finset _).mpr
      fun j _ => h _ (z j).property _ (hp n))
  choose v hv hh using he
  refine ⟨v,hv,innerTrials_of_data ?_⟩
  intro x hx
  let V (n : ℕ) := matrixSet (ρ (v n))
  have hm (n : ℕ) : ∃ y ∈ V n, dist x y < infDist x (V n) + δ n :=
    (infDist_lt_iff (matrixSet_nonempty _)).mp (lt_add_of_pos_right _ (hp n))
  choose y hy hd using hm
  refine ⟨y,hy,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (denseRange_denseSeq S).exists_dist_lt ⟨x,hx⟩ (half_pos hε)
  change dist x (z j).val < ε/2 at hj
  filter_upwards [eventually_gt_atTop j,ht.eventually_lt_const
    (show 0 < ε/4 by positivity)] with n hn hn'
  obtain ⟨t,ht',hd'⟩ := hh n j (Finset.mem_range.mpr hn)
  have hle : infDist x (V n) ≤ dist x (z j).val + dist (z j).val t :=
    (infDist_le_dist_of_mem ht').trans (dist_triangle _ _ _)
  rw [dist_comm]
  linarith only [hj,hn',hd',hle,hd n]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
