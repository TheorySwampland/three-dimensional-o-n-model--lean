module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Evaluation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Select one exponent for all terms up to a fixed degree and
then for all sections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}


def Ready (b C B n : ℕ) (δ : ℝ) (L N : ℕ) (F : Row (Test.tests A) X) :=
  ∀ r ≤ limit B L, ∀ v ∈ box B,
    ∃ (h : τ (b^(C*L) • v) (box r) ⊆ box N) (h₀ : τ 0 (box r) ⊆ box N),
      ∀ f : Reverse.Test A r, (∀ x, |f x| ≤ 1) → cheap n (gain δ L) F (difference h h₀ f)

theorem Anchor.uniform (h : Anchor b l L Z G) (ht : Tendsto L l atTop)
    (hu : Ray.priced l Z G) (u : ∀ k, Sampling X (k+1)) (n B K : ℕ) (δ : ℝ) :
    ∃ C : ℕ, K ≤ C ∧ ∀ᶠ s in l, Ready b C B n δ (L s) (S s) (Ray.row u (G s)) := by
  choose c hc using fun k => h.restore ht hu u k B δ
  let C := max K ((range (n+1)).sup c)
  let D := max B (b*C+1)
  refine ⟨C,le_max_left ..,?_⟩
  filter_upwards [h.1 D,ht.eventually (stretch b B C),(eventually_all_finset (range (n+1))).mpr
    (fun k _ => hc k C)] with s hs hv he r hr v hw
  have hr' := hr.trans (limit_mono (le_max_left B (b*C+1)) _)
  have hw' := Critical.Cut.box_subset (limit_mono (le_max_right B (b*C+1)) _) (hv _ le_rfl _ hw)
  have h₀ : r ≤ S s := by unfold D at hs; omega
  refine ⟨move_inside hw' (by unfold D at hs; omega),Drift.center h₀,fun f hf k hk => ?_⟩
  have hu := mem_range.mpr (Nat.lt_succ_of_le hk)
  exact he k hu _ ⟨Nat.mul_le_mul_right _ ((le_sup (f := c) hu).trans (le_max_right ..)),le_rfl⟩
    _ hr _ hw _ _ _ hf

theorem all_sections {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ k in sections l w J, P (Offset.base k) (Offset.row k)) :
    ∀ᶠ s in l, ∀ i : ℤ, P s (Row.index w J s i) := by
  have hs := (sections_iff (P := P)).mp h
  have sel (s : ℕ) : ∃ i : ℤ, P s (Row.index w J s i) → ∀ j : ℤ, P s (Row.index w J s j) := by
    by_cases he : ∃ j : ℤ, ¬ P s (Row.index w J s j)
    · obtain ⟨i,hi⟩ := he
      exact ⟨i,fun hp => (hi hp).elim⟩
    exact ⟨0,fun _ j => Classical.byContradiction fun h => he ⟨j,h⟩⟩
  choose i hi using sel
  exact (hs i).mono fun s hs => hi s hs

theorem uniform (h : Anchor b (sections l w J) (fun k => length a (Offset.base k))
      (fun k => Z (Offset.row k)) (S := fun k => S (Offset.row k)) (fun k => G (Offset.row k)))
    (hw : PositiveScale g w) (hj : Common g w J) (hl : l ≤ g) (ha : PositiveScale l a)
    (hu : Ray.priced g Z G) (u : ∀ k, Sampling X (k+1)) (n B K : ℕ) (δ : ℝ) :
    ∃ C : ℕ, K ≤ C ∧ ∀ᶠ s in l, ∀ i : ℤ,
      let j := Row.index w J s i
      Ready b C B n δ (length a s) (S j) (Ray.row u (G j)) := by
  have hu' : Ray.priced (sections l w J) (fun k => Z (Offset.row k))
      (S := fun k => S (Offset.row k)) (fun k => G (Offset.row k)) := by
    intro k
    obtain ⟨m,a,C,hC,he⟩ := hu k
    exact ⟨m,a,C,hC,(sections_move hw hj hl).eventually he⟩
  obtain ⟨C,hC,h⟩ := h.uniform (sections_top ha) hu' u n B K δ
  exact ⟨C,hC,all_sections (P := fun s j => Ready b C B n δ (length a s) (S j)
    (Ray.row u (G j))) h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
