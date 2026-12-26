module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Window.Sum

/-! A finite family of disjoint windows has uniform separation. Each
selection of sites can be read as a separated row, also after contracting one target. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n R L : ℕ} {φ : Space → ℝ} {w : Fin n → Space → ℝ} {p : Fin n → Space}
  {κ Λ : ℝ} {x : Fin n → Site} {b : Fin n → Bool} {g : Fin n → Fin N → ℝ}

open Metric Set

/-- The inserted window and the family of remaining windows. -/
structure Windows (L : ℕ) (φ : Space → ℝ) (w : Fin n → Space → ℝ) : Prop where
  first : Window L φ
  each : ∀ k, Window L (w k)
  outer : ∀ k, Disjoint (tsupport φ) (tsupport (w k))
  sep : ∀ k l, k ≠ l → Disjoint (tsupport (w k)) (tsupport (w l))

def Inside (w : Fin n → Space → ℝ) (p : Fin n → Space) := ∀ k, p k ∈ tsupport (w k)

def OnSites (w : Fin n → Space → ℝ) (R : ℕ) (x : Fin n → Site) :=
  Inside w fun k => point R (x k)

theorem Windows.clear (h : Windows L φ w) :
    Clear (.wave true L φ :: List.ofFn (fun k => Piece.wave true L (w k))) := by
  refine ⟨fun d hd => ?_,List.pairwise_cons.mpr ⟨fun d hd => ?_,List.pairwise_ofFn.mpr ?_⟩⟩
  · rcases List.mem_cons.mp hd with rfl | hd
    · exact h.first
    · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
      exact h.each k
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hd
    exact h.outer k
  · exact fun k l hkl => h.sep k l hkl.ne

theorem Windows.gap (h : Windows L φ w) :
    ∃ d : ℝ, 0 < d ∧ ∀ p, Inside w p →
      (∀ y ∈ tsupport φ, ∀ k, d ≤ ‖y - p k‖) ∧
      (∀ k l, k ≠ l → d ≤ ‖p k - p l‖) := by
  obtain ⟨d,hd,h1⟩ := exists_gap h.clear.1 h.clear.2
  obtain ⟨h2,h3⟩ := List.pairwise_cons.mp h1
  have h4 := List.pairwise_ofFn.mp h3
  refine ⟨d,hd,fun p hp => ⟨fun y hy k => ?_,fun k l hkl => ?_⟩⟩
  · rw [← dist_eq_norm]
    exact h2 _ (List.mem_ofFn.mpr ⟨k,rfl⟩) y hy _ (hp k)
  · rw [← dist_eq_norm]
    rcases lt_or_gt_of_ne hkl with h | h
    · exact h4 h _ (hp k) _ (hp l)
    · rw [dist_comm]
      exact h4 h _ (hp l) _ (hp k)

theorem Windows.site_table (h : Windows L φ w) (hg : Admissible i g (doubles b)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ R : ℕ, 1 ≤ R → ∀ x, OnSites w R x →
      Table i κ L R (row b g x) ∧
      ∀ y ∈ (sample R L φ).support, ‖y‖ ≤ (L : ℝ) * R ∧ ∀ k, κ * R ≤ dist y (x k) := by
  obtain ⟨d,hd,h1⟩ := h.gap
  refine ⟨d/2,half_pos hd,fun R hR x hx => ?_⟩
  obtain ⟨h2,h3⟩ := h1 _ hx
  have h4 (k) : ‖x k‖ ≤ (L : ℝ) * R :=
    site_norm hR (mem_ball_zero_iff.mp ((h.each k).2.2 (hx k))).le
  refine ⟨(table_labels g hg (fun k _ => h4 k) (fun k _ l _ hkl => dist_lower hR ?_)).perm
    (row_labels b g x).symm,fun y hy => ?_⟩
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact h3 k l hkl
  · exact ⟨site_norm hR (mem_ball_zero_iff.mp (h.first.2.2 (sample_support hy).2)).le,
      fun k => dist_lower hR (by rw [mul_div_cancel₀ _ two_ne_zero]; exact h2 _ (sample_support hy).2 k)⟩

/-- The row without position `k`, or with that position contracted once. -/
def outRow (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) (k : Fin n) :=
  ((List.finRange n).erase k).map fun l => Label.mk (b l) (g l) (x l)

def reduced (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) (k : Fin n) :=
  relic (b k) (g k) (x k) ++ outRow b g x k

theorem outRow_perm (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site) (k : Fin n) :
    (row b g x).Perm (Label.mk (b k) (g k) (x k) :: outRow b g x k) := by
  rw [row,List.ofFn_eq_map]
  exact (List.perm_cons_erase (List.mem_finRange k)).map _

theorem reduced_length (b : Fin n → Bool) (g : Fin n → Fin N → ℝ) (x : Fin n → Site)
    (k : Fin n) : (reduced b g x k).length ≤ n := by
  have h := (outRow_perm b g x k).length_eq
  rw [row,List.length_ofFn,List.length_cons] at h
  rw [reduced,List.length_append]
  cases hb : b k <;> simp [relic] <;> omega

theorem Table.reduced (ht : Table i κ Λ R (row b g x)) (k : Fin n) :
    Table i κ Λ R (Mixed.reduced b g x k) := by
  have h := ht.perm (outRow_perm b g x k)
  have h1 := h.sublist (List.sublist_cons_self _ _)
  unfold Mixed.reduced
  cases he : b k
  · exact h1
  · refine ⟨fun d hd => ?_,fun d hd => ?_,List.pairwise_cons.mpr
      ⟨(List.pairwise_cons.mp h.gap).1,h1.gap⟩⟩
    · rcases List.mem_cons.mp hd with rfl | h'
      · exact ⟨(h.good _ List.mem_cons_self).1,by simp [leg]⟩
      · exact h1.good _ h'
    · rcases List.mem_cons.mp hd with rfl | h'
      · exact h.size ⟨b k,g k,x k⟩ List.mem_cons_self
      · exact h1.size _ h'

theorem Table.inserted (ht : Table i κ Λ R (row b g x)) {f : Fin N → ℝ}
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    {y : Site} (hy : ‖y‖ ≤ Λ * R) (hd : ∀ k, κ * R ≤ dist y (x k)) :
    Table i κ Λ R (leg f y :: row b g x) := by
  refine ⟨fun d h => ?_,fun d h => ?_,List.pairwise_cons.mpr ⟨fun d h => ?_,ht.gap⟩⟩
  · rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hf,by simp [leg]⟩
    · exact ht.good _ h
  · rcases List.mem_cons.mp h with rfl | h
    · exact hy
    · exact ht.size _ h
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp h
    exact hd k


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
