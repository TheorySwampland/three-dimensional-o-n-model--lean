module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Limit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap.Positive

/-! The exchange of labels on every finite ferromagnetic graph,
large-charge/labelexchange.md (4), (5). A small coupling between all pairs of sites
makes every balanced table positive, and it is removed by continuity. The constants
depend only on the number of labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap

open Filter MeasureTheory
open StatisticalMechanics.LeeYang (prior)
open LayerBridge.Capacity (exchange continuous_exchange)
open scoped Topology InnerProductSpace

variable {I E : Type*} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

omit [Fintype I] in
theorem forall_point (P : Multiset I) : ∀ f ∈ P.map (point (I := I)), 0 ≤ f := fun f hf => by
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.1 hf
  exact point_nonneg x

theorem siteTable_zero (u v : E → I) (J : E → ℝ) (i j : Fin N) :
    siteTable u v J i j 0 0 = 1 := by
  have h := LayerBridge.Capacity.mean_const (continuous_exchange (u := u) (v := v) (J := J) N) 1
  simpa [siteTable, table, labels] using h

/-- The tables of sites on a graph in which all ordered pairs are joined satisfy the law. -/
theorem siteTable_law (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e)
    (full : ∀ x y, ∃ e, u e = x ∧ v e = y ∧ 0 < J e) : Law (siteTable u v J i j) where
  symm P M := table_symm u v J i j _ _
  nonneg P M := table_nonneg hij hJ (forall_point P) (forall_point M)
  zero P M h := table_zero hij (by simpa using h)
  pos P M h := siteTable_pos hij hJ full h
  cross P M a b c d := by
    have : Nonempty I := ⟨a⟩
    simpa only [siteTable, Multiset.map_cons] using (table_cross (u := u) (v := v) hij hJ
      (point_nonneg a) (point_nonneg b) (point_nonneg c) (point_nonneg d) (forall_point P)
      (forall_point M)).1
  uncross P M a b c d := by
    have : Nonempty I := ⟨a⟩
    simpa only [siteTable, Multiset.map_cons] using (table_cross (u := u) (v := v) hij hJ
      (point_nonneg a) (point_nonneg b) (point_nonneg c) (point_nonneg d) (forall_point P)
      (forall_point M)).2
  slide P M a b c d := by
    have : Nonempty I := ⟨a⟩
    simpa only [siteTable, Multiset.map_cons] using table_slide (u := u) (v := v) hij hJ
      (point_nonneg a) (point_nonneg b) (point_nonneg c) (point_nonneg d) (forall_point P)
      (forall_point M)
  quad P M a b c d := by
    have : Nonempty I := ⟨a⟩
    simpa only [siteTable, Multiset.map_cons] using table_quad (u := u) (v := v) hij hJ
      (point_nonneg a) (point_nonneg b) (point_nonneg d) (forall_point P) (forall_point M)
      (point_nonneg c)

/-- The graph with an additional coupling `ε` between every ordered pair of sites. -/
def filled (u v : E → I) (J : E → ℝ) (i j : Fin N) (ε : ℝ) : Multiset I → Multiset I → ℝ :=
  siteTable (Sum.elim u Prod.fst) (Sum.elim v Prod.snd) (Sum.elim J fun _ : I × I => ε) i j

theorem filled_law (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {ε : ℝ} (hε : 0 < ε) :
    Law (filled u v J i j ε) :=
  siteTable_law hij (by rintro (e | e); exacts [hJ e, hε.le])
    fun x y => ⟨Sum.inr (x, y), rfl, rfl, hε⟩

theorem filled_zero (u v : E → I) (J : E → ℝ) (i j : Fin N) :
    filled u v J i j 0 = siteTable u v J i j := by
  have h : exchange (N := N) (Sum.elim u Prod.fst) (Sum.elim v Prod.snd)
      (Sum.elim J fun _ : I × I => 0) = exchange u v J := by
    funext σ
    simp [exchange, Fintype.sum_sum_type]
  funext P M
  rw [filled, siteTable, siteTable, table, table, h]

/-- The tables are continuous in the additional coupling. -/
theorem continuous_filled (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset I) :
    Continuous fun ε => filled u v J i j ε P M := by
  have hH : Continuous fun q : ℝ × (I → Spin N) => exchange (Sum.elim u Prod.fst)
      (Sum.elim v Prod.snd) (Sum.elim J fun _ : I × I => q.1) q.2 := by
    have hs (x : I) : Continuous fun q : ℝ × (I → Spin N) => (q.2 x).val :=
      continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)
    simp only [exchange, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact (continuous_finsetSum _ fun e _ => ((hs _).inner (hs _)).const_mul _).add
      (continuous_finsetSum _ fun e _ => continuous_fst.mul ((hs _).inner (hs _)))
  have hi {F : ℝ → (I → Spin N) → ℝ} (hF : Continuous F.uncurry) :
      Continuous fun ε => ∫ σ, F ε σ ∂prior I N := by
    simpa only [Measure.restrict_univ] using
      continuous_parametric_integral_of_continuous (μ := prior I N) hF isCompact_univ
  refine (hi ?_).div (hi hH.rexp) fun ε => (LeeYang.partition_pos (continuous_exchange _ _ _ N)).ne'
  exact ((Complex.continuous_re.comp (continuous_labels i j _ _)).comp continuous_snd).mul hH.rexp

theorem tendsto_filled (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset I) :
    Tendsto (fun ε => filled u v J i j ε P M) (𝓝[>] 0) (𝓝 (siteTable u v J i j P M)) := by
  have h := (continuous_filled u v J i j P M).tendsto 0
  rw [filled_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

variable {Λ : Type*} [DecidableEq Λ] (φ : Λ → I)

/-- A given positive label of one table changes places with a label of the other, (4),
on every finite graph with nonnegative couplings, for labels placed by a map. -/
theorem graph_multiple (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) :
    Multiple fun P M : Multiset Λ => siteTable u v J i j (P.map φ) (M.map φ) :=
  Multiple.limit (eventually_mem_nhdsWithin.mono fun _ hε =>
    ((filled_law hij hJ hε).comap φ).isMultiple) fun _ _ => tendsto_filled u v J i j _ _

/-- Two equal positive labels are taken out together, (5), on every finite graph with
nonnegative couplings, for labels placed by a map. -/
theorem graph_pair (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) :
    Pair fun P M : Multiset Λ => siteTable u v J i j (P.map φ) (M.map φ) :=
  Pair.limit (eventually_mem_nhdsWithin.mono fun _ hε =>
    ((filled_law hij hJ hε).comap φ).isPair (siteTable_zero _ _ _ i j))
    fun _ _ => tendsto_filled u v J i j _ _

/-- The exchange (4) for the sites of a finite graph with nonnegative couplings. -/
theorem siteTable_multiple (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) : Multiple (siteTable u v J i j) := by
  simpa only [Multiset.map_id'] using graph_multiple (u := u) (v := v) (fun x : I => x) hij hJ

/-- The exchange (5) for the sites of a finite graph with nonnegative couplings. -/
theorem siteTable_pair (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) : Pair (siteTable u v J i j) := by
  simpa only [Multiset.map_id'] using graph_pair (u := u) (v := v) (fun x : I => x) hij hJ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Swap
end
