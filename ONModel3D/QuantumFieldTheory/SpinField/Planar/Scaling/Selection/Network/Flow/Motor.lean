module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Distant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The response of a diagram without its marked spheres being moved: the
density in the bulk, near every magnetic point and far away. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Topology

/-- The solved quantities which enter all responses. -/
structure Motor {κ : Type*} (F : Frame κ) (N : Tuning κ) (r : ℕ) (o : F.Tables)
    [MeasurableSpace κ] where
  density : F.Quantity o (Frame.Place r)
  density_weight : density.weight = F.placed r
  dual : F.Quantity o (κ × κ)
  dual_weight : dual.weight = Weight.one
  first : F.Quantity o ℕ
  first_weight : first.weight = Weight.one
  zeroth : F.Quantity o ℕ
  zeroth_weight : zeroth.weight = Weight.one
  near : F.Quantity o ((κ ⊕ Fin 2) × (Fin 2 × Fin r))
  near_weight : near.weight = Weight.one
  far : F.Quantity o (Fin F.ends.count × Fin r)
  far_weight : far.weight = Weight.one
  link : F.Quantity o Unit
  link_weight : link.weight = Weight.one
  soft : F.Quantity o Unit
  soft_weight : soft.weight = Weight.one

theorem measurable_size (B : ℝ) : Measurable fun w : Family => expense B w.2 :=
  measurable_family fun _ => measurable_expense B

theorem size_pos (B : ℝ) (w : Family) : 0 < expense B w.2 :=
  zero_lt_one.trans_le (expense_nonneg B w.2)

namespace Motor

variable {κ : Type*} {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} [Fintype κ]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] (M : Motor F N r o)

/-- The density near a magnetic point of a diagram. The last factor restores
the unit of the point. -/
def touch : F.Quantity o (Rooted × Fin r) :=
  (F.contact N M.dual M.dual_weight (F.halo N M.density M.density_weight M.zeroth M.zeroth_weight)
    M.near M.near_weight M.zeroth M.first M.zeroth_weight M.first_weight).weigh
      (M.soft.pull (fun _ => ()) measurable_const) (Symbol.pull_one M.soft_weight _ _)

/-- The density far away from a diagram. -/
def away : F.Quantity o (Hulled × Fin r) :=
  F.distant N M.density M.density_weight M.far M.far_weight

/-- The weight of a response: the weight of the diagram times its size. -/
def heavy (F : Frame κ) (r : ℕ) : Weight (Hulled × Fin r) :=
  Weight.grow (F.hulledRow r) (fun p => expense F.ratio.val p.1.1.2)
    ((measurable_size _).comp (measurable_fst.comp measurable_fst)) fun p => size_pos _ p.1.1

/-- The magnetic points of a diagram as roots. -/
def roots (p : (Hulled × Fin r) × ℕ) : Rooted × Fin r :=
  (root p.1.1.1 (slot p.1.1.1 (Nat.pair p.2 0)),p.1.2)

theorem measurable_roots : Measurable (roots (r := r)) := by
  have h : Measurable fun p : Hulled × Fin r => p.1.1 := measurable_fst.comp measurable_fst
  have hs (m : ℕ) : Measurable fun p : Hulled × Fin r => slot p.1.1 (Nat.pair m 0) :=
    (measurable_slot (Nat.pair m 0)).comp h
  have hr (m : ℕ) : Measurable fun p : Hulled × Fin r => root p.1.1 (slot p.1.1 (Nat.pair m 0)) :=
    measurable_root.comp (h.prodMk (hs m))
  have hm (m : ℕ) : Measurable fun p : Hulled × Fin r => roots (p,m) :=
    (hr m).prodMk measurable_snd
  exact measurable_from_prod_countable_left hm

open scoped Classical in
/-- The kernel which counts the magnetic points. -/
def points (p : (Hulled × Fin r) × ℕ) : ℝ := if IsPoint p.1.1.1 p.2 then 1 else 0

theorem measurable_points : Measurable (points (r := r)) :=
  measurable_from_prod_countable_left fun m => Measurable.ite
    ((measurable_fst.comp measurable_fst) (measurableSet_isPoint m)) measurable_const measurable_const

/-- The density near all magnetic points of a diagram. -/
def touches : F.Quantity o (Hulled × Fin r) :=
  Symbol.average (Measure.count : Measure ℕ)
    (F.scale (M.touch.pull roots measurable_roots)
      ((F.hulledRow r).pull Prod.fst measurable_fst) (fun _ => 1) measurable_const)
    (F.hulledRow r) rfl measurable_points
    ((measurable_size F.ratio.val).comp (measurable_fst.comp measurable_fst))
    (fun p => size_pos _ p.1.1) zero_le_one

/-- The density in the bulk. -/
def bulk : F.Quantity o (Hulled × Fin r) :=
  F.dense M.density M.density_weight N.fine Prod.fst measurable_fst (F.bulkSet N)
    (F.measurableSet_bulkSet N) (fun p => expense F.ratio.val p.1.2)
    ((measurable_size _).comp measurable_fst) fun p => size_pos _ p.1

/-- The response of a diagram, before the units of its points are fixed. -/
def raw : F.Quantity o (Hulled × Fin r) :=
  Symbol.sum (fun k : Fin 3 => match k with
    | 0 => F.scale M.bulk (heavy F r) (fun _ => 1) measurable_const
    | 1 => F.scale M.touches (heavy F r) (fun _ => 1) measurable_const
    | 2 => F.scale M.away (heavy F r) (fun _ => 1) measurable_const) (heavy F r) fun k => by
      fin_cases k <;> rfl

end Motor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
