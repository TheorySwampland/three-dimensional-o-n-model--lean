module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product.Label
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Limit

/-! The four-label comparison of large-charge/labelexchange.md, (1), for the
boundary states. The tables of the dyadic tori are tables of finite
ferromagnetic graphs and converge to the tables of the boundary state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product

open Filter MeasureTheory
open scoped Topology
open Threshold (BoundaryState)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The unit window at the image of a site. -/
def unit {T : Type} [AddCommGroup T] [DecidableEq T] (π : Site →+ T) (x : Site) : T → ℝ :=
  Pi.single (π x) 1

theorem unit_nonneg {T : Type} [AddCommGroup T] [DecidableEq T] (π : Site →+ T) (x : Site) :
    0 ≤ unit π x := Pi.single_nonneg.mpr zero_le_one

/-- A closed relation between finitely many tables passes from all finite graphs
to the boundary state. -/
theorem table_passage (h : BoundaryState β ν) (i j : Fin N) (P M : Multiset Site) :
    Tendsto (fun k => table Prod.fst (torusTarget (dyadicProjection k)) (fun _ => β) i j
      (P.map (unit (dyadicProjection k))) (M.map (unit (dyadicProjection k)))) atTop
      (𝓝 (Growth.table i j ν P M)) := Duration.tendsto_site h P M

theorem forall_unit {T : Type} [AddCommGroup T] [DecidableEq T] (π : Site →+ T) (P : Multiset Site) :
    ∀ f ∈ P.map (unit π), 0 ≤ f := fun f hf => by
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hf
  exact unit_nonneg π x

/-- Two positive and two negative labels, labelexchange.md (1). -/
theorem cross (hij : i ≠ j) (h : BoundaryState β ν) (P M : Multiset Site) (a b c d : Site) :
    √(Growth.table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * Growth.table i j ν P M) ≤
        √(Growth.table i j ν (a ::ₘ P) (c ::ₘ M) * Growth.table i j ν (b ::ₘ P) (d ::ₘ M)) +
        √(Growth.table i j ν (a ::ₘ P) (d ::ₘ M) * Growth.table i j ν (b ::ₘ P) (c ::ₘ M)) ∧
      √(Growth.table i j ν (a ::ₘ P) (c ::ₘ M) * Growth.table i j ν (b ::ₘ P) (d ::ₘ M)) ≤
        √(Growth.table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ d ::ₘ M) * Growth.table i j ν P M) +
        √(Growth.table i j ν (a ::ₘ P) (d ::ₘ M) * Growth.table i j ν (b ::ₘ P) (c ::ₘ M)) := by
  have t (P M : Multiset Site) := table_passage h i j P M
  have hk (k : ℕ) := table_cross (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    (J := fun _ => β) hij (fun _ => h.pos.le) (unit_nonneg (dyadicProjection k) a)
    (unit_nonneg (dyadicProjection k) b) (unit_nonneg (dyadicProjection k) c)
    (unit_nonneg (dyadicProjection k) d) (forall_unit (dyadicProjection k) P)
    (forall_unit (dyadicProjection k) M)
  simp only [← Multiset.map_cons] at hk
  exact ⟨le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
      (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) fun k => (hk k).1,
    le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
      (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) fun k => (hk k).2⟩

/-- Three positive labels and a negative one, labelexchange.md (1). -/
theorem slide (hij : i ≠ j) (h : BoundaryState β ν) (P M : Multiset Site) (a b c d : Site) :
    √(Growth.table i j ν (a ::ₘ b ::ₘ P) (c ::ₘ M) * Growth.table i j ν (d ::ₘ P) M) ≤
      √(Growth.table i j ν (a ::ₘ d ::ₘ P) (c ::ₘ M) * Growth.table i j ν (b ::ₘ P) M) +
      √(Growth.table i j ν (b ::ₘ d ::ₘ P) (c ::ₘ M) * Growth.table i j ν (a ::ₘ P) M) := by
  have t (P M : Multiset Site) := table_passage h i j P M
  have hk (k : ℕ) := table_slide (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    (J := fun _ => β) hij (fun _ => h.pos.le) (unit_nonneg (dyadicProjection k) a)
    (unit_nonneg (dyadicProjection k) b) (unit_nonneg (dyadicProjection k) c)
    (unit_nonneg (dyadicProjection k) d) (forall_unit (dyadicProjection k) P)
    (forall_unit (dyadicProjection k) M)
  simp only [← Multiset.map_cons] at hk
  exact le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
    (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) hk

/-- Four positive labels, labelexchange.md (1). -/
theorem quad (hij : i ≠ j) (h : BoundaryState β ν) (P M : Multiset Site) (a b c d : Site) :
    √(Growth.table i j ν (a ::ₘ b ::ₘ P) M * Growth.table i j ν (c ::ₘ d ::ₘ P) M) ≤
      √(Growth.table i j ν (a ::ₘ c ::ₘ P) M * Growth.table i j ν (b ::ₘ d ::ₘ P) M) +
      √(Growth.table i j ν (a ::ₘ d ::ₘ P) M * Growth.table i j ν (b ::ₘ c ::ₘ P) M) := by
  have t (P M : Multiset Site) := table_passage h i j P M
  have hk (k : ℕ) := table_quad (u := Prod.fst) (v := torusTarget (dyadicProjection k))
    (J := fun _ => β) hij (fun _ => h.pos.le) (unit_nonneg (dyadicProjection k) a)
    (unit_nonneg (dyadicProjection k) b) (unit_nonneg (dyadicProjection k) d)
    (forall_unit (dyadicProjection k) P) (forall_unit (dyadicProjection k) M)
    (unit_nonneg (dyadicProjection k) c)
  simp only [← Multiset.map_cons] at hk
  exact le_of_tendsto_of_tendsto' ((t _ _).mul (t _ _)).sqrt
    (((t _ _).mul (t _ _)).sqrt.add ((t _ _).mul (t _ _)).sqrt) hk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Product
end
