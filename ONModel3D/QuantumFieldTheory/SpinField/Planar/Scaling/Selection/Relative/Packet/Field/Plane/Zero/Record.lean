module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Pair
import Mathlib.Tactic.Linarith

/-! The plane through the origin and the plane halfway between
adjacent lattice layers carry translated copies of the same
common magnetic record. -/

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

@[instance_reducible] def zeroRecord := record normal 0 thickness

theorem zeroRecord_le : zeroRecord ≤ inferInstanceAs (MeasurableSpace (Field 2)) :=
  iInf_le_of_le 0 (info_le _)

def zeroForecast (Q : FieldLaw 2) : Radial.Ambient Q →L[ℝ] Radial.Ambient Q :=
  Projection.operator (normalizedLaw Q).toMeasure zeroRecord_le

theorem zero_markov (s : Radial.System Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Markov (normalizedLaw Q).toMeasure (info (upper normal 0)) (info (lower normal 0))
      zeroRecord := by
  have hd (n) : 0 < thickness n := by unfold thickness; positivity
  have hm : Antitone thickness := fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (Nat.cast_le.mpr h) _)
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ : Tendsto (fun n (_ : Fin 3) => thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => ht)
  have h₂ : Tendsto (fun n (_ : Fin 3) => -thickness n) atTop (𝓝 (0:Point 2)) :=
    tendsto_pi_nhds.mpr (fun _ => by simpa only [neg_zero,Pi.zero_apply] using ht.neg)
  refine Projection.level s hν hS hp hQ (f := normal) (continuous_apply 0) 0
    hd hm (translated s h₁ ?_) (translated s h₂ ?_) (translated s h₂ ?_) (translated s h₁ ?_)
  all_goals
    intro n y
    simp only [upper,lower,Set.mem_ofPred_eq,normal,Pi.sub_apply]
    constructor <;> intro h <;> linarith only [h]

theorem move_record {u : Point 2} {a b : ℝ} (hu : u 0 = b-a) :
    @Measurable (Field 2) (Field 2) (record normal b thickness) (record normal a thickness)
      (move u) := by
  intro U hU
  unfold record at *
  refine MeasurableSpace.measurableSet_iInf.mpr fun n => ?_
  have h := MeasurableSpace.measurableSet_iInf.mp hU n
  refine move_info (U := Projection.strip normal a (thickness n))
    (V := Projection.strip normal b (thickness n)) u ?_ h
  intro y hy
  simp only [Projection.strip,Set.mem_inter_iff,upper,lower,Set.mem_ofPred_eq,normal,
    Pi.sub_apply,hu] at hy ⊢
  constructor <;> linarith only [hy.1,hy.2]

theorem move_forecast (s : Radial.System Q Δ) {u : Point 2} (hu : u 0 = -(1/2:ℝ))
    (F : Radial.Ambient Q) :
    zeroForecast Q (Projection.pull (move_preserving s.normalized u) F) =
      Projection.pull (move_preserving s.normalized u) (forecast Q F) := by
  exact Projection.commute middle_le zeroRecord_le
    (move_preserving s.normalized u) (move_preserving s.normalized (-u))
    (fun ω => by rw [move_add,neg_add_cancel,move_zero])
    (move_record (by rw [hu,zero_sub])) (move_record (by rw [Pi.neg_apply,hu,neg_neg,sub_zero])) F

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
