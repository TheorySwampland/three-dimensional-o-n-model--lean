module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Tail.Converge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Replace the bounded point readings while keeping one fixed exterior polynomial and one bounded test that may vary with the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer

open MeasureTheory Filter Finset
open Meet.Marker (word)
open scoped Classical Topology

variable {Ω I : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype I] [DecidableEq I] {Q F : I → ℕ → Ω → ℝ} {i : I}
    {S : Finset I} {t : I → ℕ} {n N : ℕ} {ε Y : ℝ}
    {H : Ω → ℝ} {Z : ℕ → Ω → ℝ}

def partialAt (μ : Measure Ω) (H : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (Q F : I → ℕ → Ω → ℝ) (S : Finset I) (t : I → ℕ) (n : ℕ) :=
  ∫ ω, H ω * fixed F S t ω * (moving Q S n ω * Z n ω) ∂μ

def Weighted (μ : Measure Ω) (H : Ω → ℝ) (Z : ℕ → Ω → ℝ)
    (Q F : I → ℕ → Ω → ℝ) : Prop :=
  ∀ S : Finset I, ∀ i ∉ S, ∀ t : I → ℕ,
    Replaces μ (H * fixed F (insert i S) t) (Q i) (F i)
      (fun n => moving Q S n * Z n)

theorem Weighted.change (h : Weighted μ H Z Q F) (hi : i ∉ S) (t : I → ℕ)
    (N : ℕ) (he : 0 < ε) :
    ∃ m ≥ N, ∀ᶠ n in atTop, |partialAt μ H Z Q F (insert i S) t n -
      partialAt μ H Z Q F S (Function.update t i m) n| ≤ ε := by
  obtain ⟨m,hm,hs⟩ := h S i hi t N he
  refine ⟨m,hm,?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  have h₁ : partialAt μ H Z Q F (insert i S) t n =
      ∫ ω, (H * fixed F (insert i S) t) ω * (Q i n ω * (moving Q S n * Z n) ω) ∂μ := by
    rw [partialAt,moving_insert Q hi]
    simp only [Pi.mul_apply,mul_assoc]
  have h₂ : partialAt μ H Z Q F S (Function.update t i m) n =
      ∫ ω, (H * fixed F (insert i S) t) ω * (F i m ω * (moving Q S n * Z n) ω) ∂μ := by
    rw [partialAt,fixed_update F hi]
    refine integral_congr_ae (.of_forall fun ω => ?_)
    simp only [Pi.mul_apply]
    ring
  rw [h₁,h₂]
  exact hs n hn

theorem Weighted.take (h : Weighted μ H Z Q F) (S : Finset I)
    (t : I → ℕ) (ht : ∀ i, N ≤ t i) (he : 0 < ε) :
    ∃ u : I → ℕ, (∀ i, N ≤ u i) ∧
      ∀ᶠ n in atTop, |partialAt μ H Z Q F S t n -
        partialAt μ H Z Q F ∅ u n| ≤ ε := by
  induction S using Finset.induction_on generalizing t ε with
  | empty =>
    exact ⟨t,ht,.of_forall fun _ => by simpa using he.le⟩
  | @insert i S hi ih =>
    obtain ⟨m,hm,hstep⟩ := h.change hi t N (half_pos he)
    have ht' (j) : N ≤ Function.update t i m j := by
      by_cases hj : j = i
      · simpa [hj] using hm
      simpa [hj] using ht j
    obtain ⟨u,hu,hk⟩ := ih _ ht' (half_pos he)
    refine ⟨u,hu,?_⟩
    filter_upwards [hstep,hk] with n h₁ h₂
    refine (abs_sub_le _ (partialAt μ H Z Q F S (Function.update t i m) n) _).trans ?_
    linarith only [h₁,h₂]

theorem Weighted.select (h : Weighted μ H Z Q F) (N : ℕ) (he : 0 < ε) :
    ∃ u : I → ℕ, (∀ i, N ≤ u i) ∧ ∀ᶠ n in atTop,
      |(∫ ω, H ω * ((∏ i, Q i n ω) * Z n ω) ∂μ) -
        (∫ ω, H ω * ((∏ i, F i (u i) ω) * Z n ω) ∂μ)| ≤ ε := by
  obtain ⟨u,hu,hg⟩ := h.take univ (fun _ => N) (fun _ => le_rfl) he
  refine ⟨u,hu,?_⟩
  simpa [partialAt,fixed,moving,word,mul_assoc] using hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Transfer
end
