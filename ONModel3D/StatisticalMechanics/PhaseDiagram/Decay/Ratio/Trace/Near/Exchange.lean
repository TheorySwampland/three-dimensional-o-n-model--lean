module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Exchange
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Extract
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Label

/-! Exchange of labels for tables of windows, large-charge/labelexchange.md (1), and the
removal of one negative window together with one positive window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open Filter MeasureTheory
open scoped Topology
open Duration (Window windowed two push push_nonneg)

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Two positive and two negative windows on a common background. -/
theorem cross (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P M : Multiset Window}
    {a b c d : Window} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hP : ∀ v ∈ P, 0 ≤ v) (hM : ∀ v ∈ M, 0 ≤ v) :
    √(windowed i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * windowed i j ν P M) ≤
        √(windowed i j ν (a ::ₘ P) (c ::ₘ M) * windowed i j ν (b ::ₘ P) (d ::ₘ M)) +
        √(windowed i j ν (a ::ₘ P) (d ::ₘ M) * windowed i j ν (b ::ₘ P) (c ::ₘ M)) ∧
      √(windowed i j ν (a ::ₘ P) (c ::ₘ M) * windowed i j ν (b ::ₘ P) (d ::ₘ M)) ≤
        √(windowed i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * windowed i j ν P M) +
        √(windowed i j ν (a ::ₘ P) (d ::ₘ M) * windowed i j ν (b ::ₘ P) (c ::ₘ M)) := by
  have t (P M : Multiset Window) := Duration.tendsto_table (i := i) (j := j) h P M
  have hn (k : ℕ) {S : Multiset Window} (hS : ∀ v ∈ S, 0 ≤ v) :
      ∀ f ∈ S.map (push (dyadicProjection k)), 0 ≤ f := fun f hf => by
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hf
    exact push_nonneg _ (hS v hv)
  have hk (k : ℕ) := Product.table_cross (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    (J := fun _ => β) hij (fun _ => h.pos.le) (push_nonneg (dyadicProjection k) ha)
    (push_nonneg (dyadicProjection k) hb) (push_nonneg (dyadicProjection k) hc)
    (push_nonneg (dyadicProjection k) hd) (hn k hP) (hn k hM)
  simp only [← Multiset.map_cons] at hk
  exact ⟨le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
      (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) fun k => (hk k).1,
    le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
      (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) fun k => (hk k).2⟩

/-- A negative window is removed together with one of the positive windows. -/
theorem pivot (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {P M : Multiset Window}
    {W : Window} (hP : ∀ v ∈ P, 0 ≤ v) (hW : 0 ≤ W) (hM : ∀ v ∈ M, 0 ≤ v)
    (hc : P.card = M.card + 1) : ∃ a P', P = a ::ₘ P' ∧ windowed i j ν P (W ::ₘ M) ≤
      (P.card : ℝ) ^ 2 * (two i j ν a W * windowed i j ν P' M) := by
  classical
  have he : (Finset.univ : Finset P.ToType).val.map (fun x => x.1) = P := Multiset.map_univ_coe P
  have hu : (Finset.univ : Finset P.ToType).card = P.card := by
    rw [Finset.card_univ, Multiset.card_coe]
  obtain ⟨b, hb, hle⟩ := Duration.extract_one (Duration.positive h hij) (Duration.root_exchange h hij)
    (f := fun x : P.ToType => x.1) (fun x => hP _ Multiset.coe_mem) hW Finset.univ M hM (hu.trans hc)
  rw [he, hu] at hle
  refine ⟨b.1, _, ?_, hle⟩
  rw [← Multiset.map_cons (f := fun x : P.ToType => x.1), ← Finset.insert_val_of_notMem
    (Finset.notMem_erase b _), Finset.insert_erase hb, he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
