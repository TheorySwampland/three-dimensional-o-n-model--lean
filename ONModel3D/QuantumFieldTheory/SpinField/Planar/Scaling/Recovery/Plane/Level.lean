module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Zero.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation
public import Mathlib.Tactic.Linarith

/-! The zero plane separates a stationary nondegenerate limit on arbitrary lattice spacings. Both the interior and exterior projections converge by translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level

open Critical Filter MeasureTheory
open Scaling Scaling.Collision
open Scaling.Selection.Letter.Packet.Field
open Scaling.Selection.Letter.Packet.Field.Plane
open NonGaussian (betaChi)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Separation.Boundary (Markov ProjectionLimit)
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw 2} {ν : Collision.State} {S : LatticeFamily}

open Projection (upper lower strip)
open Annulus (move move_info move_add move_zero)

theorem translated (hm : ∀ x, MeasurePreserving (move x) μ.toMeasure μ.toMeasure)
    {U : Set (Point 2)} {D : ℕ → Set (Point 2)}
    {x : ℕ → Point 2} (hx : Tendsto x atTop (𝓝 0))
    (hd : ∀ n y, y ∈ D n ↔ y-x n ∈ U) :
    ProjectionLimit μ.toMeasure (fun n => info (D n)) (info U) := by
  refine Projection.transport (info_le _) (fun _ => info_le _)
    (fun n => hm (x n))
    (fun n => hm (-x n)) ?_ ?_ ?_ (strong hm hx)
  · intro n ω
    rw [move_add,neg_add_cancel,move_zero]
  · exact fun n => move_info _ fun y => (hd n y).mpr
  intro n
  refine move_info _ fun y hy => ?_
  simpa only [sub_neg_eq_add,add_sub_cancel_right] using (hd n _).mp hy

theorem markov (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {a : ℕ → Spacing} {z : Spacing → Spacing} (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hm : ∀ x, MeasurePreserving (move x) μ.toMeasure μ.toMeasure) :
    Markov μ.toMeasure (info (upper normal 0)) (info (lower normal 0)) zeroRecord := by
  have hd (n) : 0 < thickness n := by unfold thickness; positivity
  have hdec : Antitone thickness := fun _ _ h =>
    one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun n (_ : Fin 3) => thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => ht)
  have h₂ : Tendsto (fun n (_ : Fin 3) => -thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => by simpa only [neg_zero,Pi.zero_apply] using ht.neg)
  have hup : Continuous normal := continuous_apply 0
  refine Separation.Boundary.limit (W := fun n => strip normal 0 (thickness n))
    (A := fun n => upper normal (0 + thickness n)) (B := fun n => lower normal (0-thickness n))
    (C := fun n => upper normal (0-thickness n)) (D := fun n => lower normal (0+thickness n))
    ?_ ?_ (translated hm h₁ ?_) (translated hm h₂ ?_) (translated hm h₂ ?_)
    (translated hm h₁ ?_) (fun _ => Set.inter_subset_left) (fun _ => Set.inter_subset_right)
  · exact fun _ _ hi _ hx => ⟨lt_of_le_of_lt (sub_le_sub_left (hdec hi) _) hx.1,
      lt_of_lt_of_le hx.2 (add_le_add_right (hdec hi) _)⟩
  · intro n
    refine Separation.of_closed hν hS ha hl hn (isClosed_le continuous_const hup)
      (isClosed_le hup continuous_const) ?_ ?_ (fun x hx => (show 0+thickness n < normal x from hx).le)
      (fun x hx => (show normal x < 0-thickness n from hx).le)
    · refine Set.disjoint_left.mpr fun x hx hy => ?_
      exact (show 0-thickness n < 0+thickness n by linarith only [hd n]).not_ge (hx.trans hy)
    ext x
    change ¬ (0-thickness n < normal x ∧ normal x < 0+thickness n) ↔
      0+thickness n ≤ normal x ∨ normal x ≤ 0-thickness n
    rw [not_and_or,not_lt,not_lt,or_comm]
  all_goals
    intro n y
    simp only [upper,lower,Set.mem_ofPred_eq,normal,Pi.sub_apply]
    constructor <;> intro h <;> linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Level
end
