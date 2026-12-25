module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg.Law
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! The exchange of windowed labels at a boundary state, large-charge/labelexchange.md
(4), (5). The additional coupling between all pairs of sites is removed first, and the
finite tori tend to the boundary state afterwards. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg

open Filter MeasureTheory
open scoped Topology
open Product (table table_symm)
open Product.Swap (Multiple Pair Law point siteTable_zero tendsto_filled)
open Duration (Window windowed push push_nonneg)

section Graph

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ}

/-- The table of windows with an additional coupling `ε` between every ordered pair of
sites, as `Product.Swap.filled` for sites. -/
def filled (u v : E → I) (J : E → ℝ) (i j : Fin N) (ε : ℝ) (P M : Multiset (I → ℝ)) : ℝ :=
  table (Sum.elim u Prod.fst) (Sum.elim v Prod.snd) (Sum.elim J fun _ : I × I => ε) i j P M

private theorem tendsto_positive (u v : E → I) (J : E → ℝ) (i j : Fin N) (K : Multiset I)
    (P : Multiset (I → ℝ)) : ∀ S : Multiset I,
    Tendsto (fun ε => filled u v J i j ε (P + S.map point) (K.map point)) (𝓝[>] 0)
      (𝓝 (table u v J i j (P + S.map point) (K.map point))) := by
  induction P using Multiset.induction_on with
  | empty =>
    intro S
    simpa only [zero_add] using! tendsto_filled u v J i j S K
  | cons f P ih =>
    intro S
    simp only [filled, Multiset.cons_add, positive_expand _ _ f]
    refine tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ ?_
    simpa only [Multiset.map_cons, Multiset.add_cons] using! ih (x ::ₘ S)

/-- The tables of windows tend to those of the original graph. -/
theorem tendsto_window (u v : E → I) (J : E → ℝ) (i j : Fin N) (P M : Multiset (I → ℝ)) :
    Tendsto (fun ε => filled u v J i j ε P M) (𝓝[>] 0) (𝓝 (table u v J i j P M)) := by
  have h (M : Multiset (I → ℝ)) : ∀ K : Multiset I,
      Tendsto (fun ε => filled u v J i j ε P (M + K.map point)) (𝓝[>] 0)
        (𝓝 (table u v J i j P (M + K.map point))) := by
    induction M using Multiset.induction_on with
    | empty =>
      intro K
      simpa only [zero_add, Multiset.map_zero, add_zero] using tendsto_positive u v J i j K P 0
    | cons f M ih =>
      intro K
      simp only [filled, Multiset.cons_add, negative_expand _ _ f]
      refine tendsto_finsetSum _ fun x _ => Tendsto.const_mul _ ?_
      simpa only [Multiset.map_cons, Multiset.add_cons] using! ih (x ::ₘ K)
  simpa only [Multiset.map_zero, add_zero] using h M 0

variable {Λ : Type*} {φ : Λ → I → ℝ}

theorem filled_law (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) {ε : ℝ} (hε : 0 < ε) (h₀ : ∀ a, 0 ≤ φ a)
    (h₁ : ∀ a, φ a ≠ 0) :
    Law fun P M : Multiset Λ => filled u v J i j ε (P.map φ) (M.map φ) :=
  window_law hij (by rintro (e | e); exacts [hJ e, hε.le])
    (fun x y => ⟨Sum.inr (x, y), rfl, rfl, hε⟩) h₀ h₁

variable [DecidableEq Λ]

/-- The exchange (4) for windows on a finite graph with nonnegative couplings. -/
theorem graph_multiple (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (h₀ : ∀ a, 0 ≤ φ a) (h₁ : ∀ a, φ a ≠ 0) :
    Multiple fun P M : Multiset Λ => table u v J i j (P.map φ) (M.map φ) :=
  Multiple.limit (eventually_mem_nhdsWithin.mono fun _ hε =>
    (filled_law hij hJ hε h₀ h₁).isMultiple) fun _ _ => tendsto_window u v J i j _ _

/-- The exchange (5) for windows on a finite graph with nonnegative couplings. -/
theorem graph_pair (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (h₀ : ∀ a, 0 ≤ φ a) (h₁ : ∀ a, φ a ≠ 0) :
    Pair fun P M : Multiset Λ => table u v J i j (P.map φ) (M.map φ) :=
  Pair.limit (eventually_mem_nhdsWithin.mono fun _ hε =>
    (filled_law hij hJ hε h₀ h₁).isPair (siteTable_zero _ _ _ i j))
    fun _ _ => tendsto_window u v J i j _ _

end Graph

/-- The image of a nonzero nonnegative window does not vanish. -/
theorem push_ne_zero {T : Type} [AddCommGroup T] [DecidableEq T] (p : Site →+ T) {w : Window}
    (h₀ : 0 ≤ w) (h₁ : w ≠ 0) : push p w ≠ 0 := by
  obtain ⟨x, hx⟩ := Finsupp.ne_iff.mp h₁
  refine fun h => hx (le_antisymm ?_ (h₀ x))
  have hs := Finset.single_le_sum (f := fun y => if p y = p x then w y else 0)
    (fun y _ => ite_nonneg (h₀ y) le_rfl) (Finsupp.mem_support_iff.mpr hx)
  rw [ite_eq_left rfl] at hs
  exact hs.trans_eq (congrFun h (p x))

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ : Type*} [DecidableEq Λ] (φ : Λ → Window)

omit [DecidableEq Λ] in
/-- The tables of the pushed windows of the dyadic tori tend to those of the state. -/
theorem tendsto_label (h : Threshold.BoundaryState β ν) (i j : Fin N) (P M : Multiset Λ) :
    Tendsto (fun k => table Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (P.map fun a => push (dyadicProjection k) (φ a))
      (M.map fun a => push (dyadicProjection k) (φ a))) atTop
      (𝓝 (windowed i j ν (P.map φ) (M.map φ))) := by
  simpa only [Multiset.map_map, Function.comp_def] using
    Duration.tendsto_table (i := i) (j := j) h (P.map φ) (M.map φ)

/-- A given positive window of one table changes places with a window of the other, (4). -/
theorem windowed_multiple (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (h₀ : ∀ a, 0 ≤ φ a)
    (h₁ : ∀ a, φ a ≠ 0) :
    Multiple fun P M : Multiset Λ => windowed i j ν (P.map φ) (M.map φ) :=
  Multiple.limit (Eventually.of_forall fun k => graph_multiple hij (fun _ => h.pos.le)
    (fun a => push_nonneg (dyadicProjection k) (h₀ a))
    fun a => push_ne_zero (dyadicProjection k) (h₀ a) (h₁ a)) (tendsto_label φ h i j)

/-- Two equal positive windows are taken out together, (5). -/
theorem windowed_pair (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (h₀ : ∀ a, 0 ≤ φ a)
    (h₁ : ∀ a, φ a ≠ 0) :
    Pair fun P M : Multiset Λ => windowed i j ν (P.map φ) (M.map φ) :=
  Pair.limit (Eventually.of_forall fun k => graph_pair hij (fun _ => h.pos.le)
    (fun a => push_nonneg (dyadicProjection k) (h₀ a))
    fun a => push_ne_zero (dyadicProjection k) (h₀ a) (h₁ a)) (tendsto_label φ h i j)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Leg
end
