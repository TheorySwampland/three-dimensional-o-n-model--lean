module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Positive.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import Mathlib.Tactic.Linarith

/-! Pin the full midplane by decreasing open strips. The fixed
translation action carries the actual regional observations as
their boundary moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Filter MeasureTheory
open Equator.Rigid (normalizedLaw)
open NonGaussian (betaChi)
open Recovery.Strong.Magnetic (info info_le)
open Recovery.Separation.Boundary (Markov ProjectionLimit)
open QFTInfra.Foundation (Point)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

open Projection (upper lower record)
open Annulus (move move_preserving move_info move_add move_zero)

theorem translated (s : Radial.System Q Δ)
    {U : Set (Point 2)} {D : ℕ → Set (Point 2)}
    {x : ℕ → Point 2} (hx : Tendsto x atTop (𝓝 0))
    (hd : ∀ n y, y ∈ D n ↔ y-x n ∈ U) :
    ProjectionLimit (normalizedLaw Q).toMeasure (fun n => info (D n)) (info U) := by
  refine Projection.transport (info_le _) (fun _ => info_le _)
    (fun n => move_preserving s.normalized (x n))
    (fun n => move_preserving s.normalized (-x n)) ?_ ?_ ?_ (strong_move s hx)
  · intro n ω
    rw [move_add,neg_add_cancel,move_zero]
  · exact fun n => move_info _ fun y => (hd n y).mpr
  intro n
  refine move_info _ fun y hy => ?_
  simpa only [sub_neg_eq_add,add_sub_cancel_right] using (hd n _).mp hy

def normal (x : Point 2) := x 0
def thickness (n : ℕ) := 1 / ((n:ℝ)+1)
@[instance_reducible] def middle := record normal (1/2) thickness

theorem middle_le : middle ≤ inferInstanceAs (MeasurableSpace (Field 2)) :=
  iInf_le_of_le 0 (info_le _)

def forecast (Q : FieldLaw 2) : Radial.Ambient Q →L[ℝ] Radial.Ambient Q :=
  Projection.operator (normalizedLaw Q).toMeasure middle_le

theorem middle_markov (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Markov (normalizedLaw Q).toMeasure (info above) (info belowPlane) middle := by
  have hd (n) : 0 < thickness n := by unfold thickness; positivity
  have hm : Antitone thickness := fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun n (_ : Fin 3) => thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => ht)
  have h₂ : Tendsto (fun n (_ : Fin 3) => -thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => by simpa only [neg_zero,Pi.zero_apply] using ht.neg)
  refine Projection.level s hν hS hp hQ (f := normal) (continuous_apply 0) (1/2)
    hd hm (translated s h₁ ?_) (translated s h₂ ?_) (translated s h₂ ?_) (translated s h₁ ?_)
  all_goals
    intro n y
    simp only [upper,lower,Set.mem_ofPred_eq,normal,Pi.sub_apply]
    constructor <;> intro h <;> linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
