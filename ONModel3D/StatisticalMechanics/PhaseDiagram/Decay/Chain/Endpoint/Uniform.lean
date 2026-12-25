module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Endpoint.Recentre
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Residue.Exclude

/-! The words of endpoint.md are bounded uniformly in their points, as long as these keep a
fixed distance from each other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory Metric
open Tensor (point corner norm_corner_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {ε K : ℝ} {L n R : ℕ} {p : Space}

/-- The labels at one point. -/
theorem kind_close (hε : 0 < ε) (hR : 1 ≤ R) (h2 : 2 / (R:ℝ) ≤ ε / 2) (hK : 1 ≤ K)
    (hw : ∀ (s : Bool) (p : Space), Ring K R ε p (.wave s (shell L ε p R))) (κ : Kind) :
    (∀ a ∈ κ.pieces L ε p, (a.atom R).weight ≤ K ∧
      ∀ x ∈ (a.atom R).region, ‖point R x - p‖ ≤ 3 / 2 * ε) ∧
    (κ.pieces L ε p).Pairwise fun a b => ∀ x ∈ (a.atom R).region, ∀ y ∈ (b.atom R).region,
      ε / 4 * R ≤ dist x y := by
  have hc : ‖point R (corner R p) - p‖ ≤ 2 / R := norm_corner_le hR p
  have h1 (s : Bool) : ((Piece.pole s p).atom R).weight ≤ K ∧
      ∀ x ∈ ((Piece.pole s p).atom R).region, ‖point R x - p‖ ≤ 3 / 2 * ε :=
    ⟨hK,fun x hx => by rw [Finset.mem_singleton.mp hx]; linarith⟩
  have h3 (s : Bool) : ((Piece.spot s p).atom R).weight ≤ K ∧
      ∀ x ∈ ((Piece.spot s p).atom R).region, ‖point R x - p‖ ≤ 3 / 2 * ε :=
    ⟨by simpa [Piece.atom,Atom.weight] using hK,fun x hx => by
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]; linarith⟩
  have h4 (s : Bool) : ((Piece.well s L ε p).atom R).weight ≤ K ∧
      ∀ x ∈ ((Piece.well s L ε p).atom R).region, ‖point R x - p‖ ≤ 3 / 2 * ε :=
    ⟨(hw s p).1,fun x hx => (well_region hε p (sample_support hx).2).2⟩
  cases κ with
  | double t => exact ⟨by simpa [Kind.pieces] using h1 t,by simp [Kind.pieces]⟩
  | single t => exact ⟨by simpa [Kind.pieces] using h3 t,by simp [Kind.pieces]⟩
  | residue s t =>
    refine ⟨by simpa only [Kind.pieces,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
      forall_eq] using ⟨h4 s,h1 t⟩,?_⟩
    simp only [Kind.pieces,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq,
      IsEmpty.forall_iff,implies_true,List.Pairwise.nil,and_true]
    intro x hx y hy
    rw [Finset.mem_singleton.mp hy]
    have h5 := (well_region hε p (sample_support hx).2).1
    refine dist_lower hR ?_
    have h6 := norm_sub_norm_le (point R x - p) (point R (corner R p) - p)
    rw [sub_sub_sub_cancel_right] at h6
    linarith

theorem word_uniform (hb : Bounded i j ν) (hε : 0 < ε) (L : ℕ) (κ : Fin n → Kind) :
    ∃ M : ℝ, ∀ᶠ R : ℕ in atTop, ∀ c : Fin n → Space, (∀ k, ‖c k‖ + 2 * ε < L) →
      (∀ k l, k ≠ l → 4 * ε < ‖c k - c l‖) → |read i j ν (word L ε c κ) R| ≤ M := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨1,.of_forall fun R c _ _ => by simp [word,read_nil]⟩
    · exact ⟨0,.of_forall fun R c h => absurd (h ⟨0,hn⟩) (by
        push_cast
        linarith [norm_nonneg (c ⟨0,hn⟩)])⟩
  obtain ⟨K,hK,h1⟩ := ring_shell hε L
  let l := ((List.finRange n).flatMap fun k => (κ k).pieces L ε (0:Space)).length
  obtain ⟨M,R₀,h2⟩ := hb l (ε / 4) L K (by positivity)
  refine ⟨M,?_⟩
  filter_upwards [half_small hε,eventually_ge_atTop R₀] with R hR hR0 c hc hd
  have hR' : (0:ℝ) < R := by exact_mod_cast hR.1
  have h3 (k : Fin n) := kind_close (p := c k) hε hR.1 hR.2 hK (fun s p => h1 R s p hR.1 hL) (κ k)
  refine h2 R hR0 _ (le_of_eq ?_) ⟨fun e he => ?_,List.pairwise_map.mpr ?_⟩
  · rw [List.length_map]
    simp only [l,word,List.length_flatMap]
    congr 1
    refine List.map_congr_left fun k _ => ?_
    cases κ k <;> rfl
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨k,-,hk⟩ := List.mem_flatMap.mp ha
    refine ⟨((h3 k).1 a hk).1,fun x hx => site_norm hR.1 ?_⟩
    have h4 := ((h3 k).1 a hk).2 x hx
    linarith [norm_le_norm_sub_add (point R x) (c k),hc k]
  · refine List.pairwise_flatMap.mpr ⟨fun k _ => (h3 k).2,(List.nodup_finRange n).imp
      fun {k m} hkm a ha b hb x hx y hy => ?_⟩
    have h4 := ((h3 k).1 a ha).2 x hx
    have h5 := ((h3 m).1 b hb).2 y hy
    refine dist_lower hR.1 ?_
    have h6 := hd k m hkm
    have h7 : ‖c k - c m‖ ≤ ‖point R x - point R y‖ + ‖point R x - c k‖ + ‖point R y - c m‖ := by
      calc ‖c k - c m‖ = ‖(point R x - point R y) - (point R x - c k) + (point R y - c m)‖ := by
            congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
