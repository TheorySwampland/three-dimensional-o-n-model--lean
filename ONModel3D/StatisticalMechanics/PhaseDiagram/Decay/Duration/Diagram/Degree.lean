module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Signed

/-! The degree bound in the auxiliary variable is independent of the number of auxiliary
sites. Each auxiliary vertex must be matched to an original vertex. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Filter MeasureTheory Finset Selector.Circle
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open QuantumFieldTheory.SpinField.NonGaussian.Pairing (pairSum pairSum_empty)
open Tensor (corner)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n : ℕ} {f : Fin n → Fin N → ℝ} {p : Fin n → Space} {s A D : Finset (Fin n)}

section
variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T : Finset ι}

theorem internal_edge {σ : Equiv.Perm ι} (hσ : σ ∈ matchings (S ∪ T))
    (hcard : S.card < T.card) : ∃ a ∈ T, σ a ∈ T ∧ a < σ a := by
  obtain ⟨h1, h2⟩ := mem_matchings.mp hσ
  have he : ∃ a ∈ T, σ a ∈ T := by
    by_contra! h
    refine hcard.not_ge (card_le_card_of_injOn σ (fun a ha => ?_) σ.injective.injOn)
    have ha' := (h2 a).mpr (mem_union_right S ha)
    have hb := (h2 (σ a)).mp (fun he => ha' (σ.injective he))
    exact (mem_union.mp hb).resolve_right (h a ha)
  obtain ⟨a, ha, hb⟩ := he
  rcases lt_or_gt_of_ne ((h2 a).mpr (mem_union_right S ha)) with hlt | hgt
  · exact ⟨σ a, hb, by rw [h1]; exact ⟨ha, hlt⟩⟩
  · exact ⟨a, ha, hb, hgt⟩

theorem wire_zero {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {u v : E → I}
    {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (i j : Fin N) {r : ι → ι → ℝ}
    (hr : ∀ a ∈ T, ∀ b ∈ T, r a b = 0) (hcard : S.card < T.card) (x : ι → I) :
    wire u v hJ i j r x (S ∪ T) = 0 := by
  rw [wire, sum_eq_zero (fun σ hσ => ?_), zero_div]
  obtain ⟨a, ha, hb, hlt⟩ := internal_edge hσ hcard
  rw [edgeProd, prod_eq_zero (mem_filter.mpr ⟨mem_univ a, hlt⟩)
    (by rw [hr a ha _ hb, zero_div]), zero_mul]

end

theorem word_too_many (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hA : ∀ a ∈ A, ∀ b ∈ A, skew i (f a) (f b) = 0)
    (hc : s.card + D.card < A.card) (x : Fin n → Site) (R : ℕ) :
    word i j ν R f x (s ∪ A) D = 0 := by
  have h1 : (read ν (fun k => null i (f k)) x (s ∪ A) D).re = 0 := by
    refine tendsto_nhds_unique (tendsto_pack h hij f x (s ∪ A) D) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    rw [tour_pack, pack, seats_aux]
    refine (wire_zero _ _ _ ?_ ?_ _).symm
    · exact fun a ha b hb => hA _ (base_mem (seats_subset (empty_subset _) ha))
        _ (base_mem (seats_subset (empty_subset _) hb))
    · rw [card_seats, card_seats, card_empty, Nat.add_zero]
      exact hc
  rw [word, h1, zero_div]

theorem read_real (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (s D : Finset (Fin n)) :
    ((read ν (fun k => null i (f k)) x s D).re : ℂ) = read ν (fun k => null i (f k)) x s D := by
  have ht := Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_pack h hij f x s D)
  refine tendsto_nhds_unique ht ((tendsto_turn h (continuous_looks (fun k => null i (f k))
    x s D)).congr fun k => ?_)
  rw [Function.comp_apply, turn_word,
    mom_pack hij (strength h k) fun k l => null_dot i (f k) (f l)]
  rfl

theorem read_odd (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (f : Fin n → Fin N → ℝ) (x : Fin n → Site) (hod : Odd (s.card + D.card)) :
    read ν (fun k => null i (f k)) x s D = 0 := by
  have h1 : (read ν (fun k => null i (f k)) x s D).re = 0 := by
    refine tendsto_nhds_unique (tendsto_pack h hij f x s D) ?_
    refine tendsto_const_nhds.congr fun k => ?_
    exact (wire_odd _ _ _ (by rw [card_seats]; exact hod)).symm
  rw [← read_real h hij, h1, Complex.ofReal_zero]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
