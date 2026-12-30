module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Solve all auxiliary systems at a reference table and assemble the response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open MeasureTheory Set Filter
open Critical (Spacing)
open scoped Topology

namespace Frame

variable {κ ι : Type*} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (F : Frame κ) (N : Tuning κ) {o : F.Tables} {V : Family → ℝ}

/-- The factor of a point whose unit becomes finer, with all its powers. -/
def climb (hV : Steady F.cost F.period_pos o V) (m : ℕ)
    (h : bounded ((F.couples o m).form V) 1 ≠ 0)
    (h' : |(F.finer m).val| * ‖bounded ((F.gauge hV m h).form V) ()‖ < 1) : F.Quantity o ℕ :=
  (F.gauge hV m h).series rfl hV (F.finer m).val h'

/-- The coefficients of the update between the symmetric combinations of the
templates. -/
def folded (S : F.Quantity o (ℕ × (κ × κ))) (hS : S.weight = Weight.one) (p : ι × κ → ℝ)
    (q : κ × ι → ℝ) : F.Quantity o (ℕ × (ι × ι)) :=
  Symbol.sum (fun k : κ × κ => (S.pull (fun n : ℕ × (ι × ι) => (n.1,k)) .of_discrete).times
    ((F.fixedTable o fun x : (ι × κ) × (κ × ι) => p x.1 * q x.2).pull
      (fun n => ((n.2.1,k.1),(k.2,n.2.2))) .of_discrete) (Symbol.pull_one hS _ _) rfl) Weight.one
    fun _ => rfl

variable (ι) (r : ℕ)

/-- The conditions at the reference table under which all systems are solved. -/
structure Solvable (o : F.Tables) (V : Family → ℝ) where
  steady : Steady F.cost F.period_pos o V
  pairing : IsUnit (matrix (bounded ((F.pairing o).form V)))
  fold : ι × κ → ℝ
  spread : κ × ι → ℝ
  equation : Chart.Equation (bounded ((F.folded (F.rungs (F.dual steady pairing) rfl) rfl fold
    spread).form V)) (Fin r → ℝ)
    (Update (Fin r → ℝ) (ι → ℝ) × Column (Fin r → ℝ) (ι → ℝ) × ((Fin r → ℝ) →L[ℝ] Fin r → ℝ))
    (Update (Fin r → ℝ) (ι → ℝ) × Column (Fin r → ℝ) (ι → ℝ) × ((Fin r → ℝ) →L[ℝ] Fin r → ℝ))
  long : bounded ((F.couples o F.long).form V) 1 ≠ 0
  long' : |(F.finer F.long).val| * ‖bounded ((F.gauge steady F.long long).form V) ()‖ < 1
  fine : bounded ((F.couples o N.finer).form V) 1 ≠ 0
  fine' : |(F.finer N.finer).val| * ‖bounded ((F.gauge steady N.finer fine).form V) ()‖ < 1
  apart : bounded ((F.couples o N.apart).form V) 1 ≠ 0
  soft : bounded ((F.couples o N.soft).form V) 1 ≠ 0
  point : IsUnit (border N.normal (bounded (Sum.elim
    ((F.propagator (F.rungs (F.dual steady pairing) rfl) rfl (F.climb steady F.long long long') rfl).form V)
    ((F.fixed N (F.geometric (F.climb steady F.long long long') rfl) rfl).form V))))
  empty : IsUnit (border (fun _ : Fin 1 => N.vacuum) (bounded (Sum.elim
    ((F.propagator (F.rungs (F.dual steady pairing) rfl) rfl (F.flat o) rfl).form V)
    ((F.hollowed o).form V))))

namespace Solvable

variable {ι F N r} (s : F.Solvable ι N r o V)

/-- The dual matrix of the templates. -/
def twin : F.Quantity o (κ × κ) := F.dual s.steady s.pairing

/-- The coefficients of the update. -/
def ladder : F.Quantity o (ℕ × (κ × κ)) := F.rungs s.twin rfl

/-- The column of the marginal vectors and the period matrix, between the
symmetric combinations of the templates. -/
def unknown : F.Quantity o (Unknown ι r) :=
  (F.folded s.ladder rfl s.fold s.spread).through rfl s.steady s.equation.solution
    s.equation.analytic unknownEntry

/-- The dual matrix applied to the readings of the marginal vectors. -/
def column : F.Quantity o (κ × Fin r) :=
  F.act s.twin rfl (F.act (F.fixedTable o s.spread) rfl
    (s.unknown.pull (fun q : ι × Fin r => .inl q) .of_discrete) rfl) rfl

/-- The powers of the unit factor of one long step. -/
def climb : F.Quantity o ℕ := F.climb s.steady F.long s.long s.long'

/-- The scalar density at a new point of an arbitrary diagram. -/
def density : F.Quantity o (Frame.Place r) :=
  F.refined N.finer (F.finer N.finer).val
    (F.opened (F.insert (F.charge s.column rfl) rfl) (F.clamp s.twin rfl) rfl
      N.depth) (F.climb s.steady N.finer s.fine s.fine') rfl

/-- All auxiliary systems are solved. -/
def motor : Motor F N r o where
  density := s.density
  density_weight := rfl
  dual := s.twin
  dual_weight := rfl
  first := s.climb
  first_weight := rfl
  zeroth := F.geometric s.climb rfl
  zeroth_weight := rfl
  near := F.respond (Symbol.bordered (F.propagator s.ladder rfl s.climb rfl)
      (F.fixed N (F.geometric s.climb rfl) rfl) rfl rfl s.steady N.normal s.point) rfl
    (F.source N s.density rfl (F.geometric s.climb rfl) rfl) rfl
  near_weight := rfl
  far := F.reply s.twin rfl (Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
      (F.hollowed o) rfl rfl s.steady (fun _ => N.vacuum) s.empty) rfl (F.tail N s.density rfl) rfl
  far_weight := rfl
  link := F.gauge s.steady N.apart s.apart
  link_weight := rfl
  soft := F.gauge s.steady N.soft s.soft
  soft_weight := rfl

/-- The response of all diagrams to the marginal directions. -/
def response : F.Quantity o (Family × Fin r) := s.motor.response

end Solvable

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
