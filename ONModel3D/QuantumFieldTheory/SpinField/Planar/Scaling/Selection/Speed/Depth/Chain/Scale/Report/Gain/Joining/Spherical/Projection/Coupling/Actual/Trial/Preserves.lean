module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Vicinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Transfer

/-! A retained row is supported on the simultaneous intersection of
all admissible input supports enlarged by the inserted cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar

open Network Network.Flow
open Network.Flow.Mark (Space Book)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Magnetic (allowed Compatible)
open Spherical.Projection.Registration (Model)
open Spherical.Atlas (Cell)
open Shield.Frontier.Letter.Activation.Record.Arc
open Filter MeasureTheory Finset
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {S : Finset (Cell n)} {p : Cell n} {r : ℝ}
    {z w : Atlas.Space} {g : Graph}

local notation "D" => (1/(n:ℝ))
local notation "V" => Surface.Chart M n


open Letter.Period.Magnetic (N)
set_option maxHeartbeats 1600000

def Preserves (M : Model F) (p : Cell n) (x y : Graph) : Prop :=
  ∀ S : Finset (Cell n), M.Valid Cell.center (1/(n:ℝ)) S x →
    M.Valid Cell.center (1/(n:ℝ)) (insert p S) y

theorem preserves_self (M : Model F) (p : Cell n) (x : Graph) : Preserves M p x x := by
  intro S h
  exact Model.recenter h (fun i hi => ⟨i,mem_insert_of_mem hi,by rw [dist_self,zero_add]⟩)

theorem preserves_measurable (M : Model F) (p : Cell n) (x : Graph) :
    MeasurableSet {y : Surface.Chart M n | Preserves M p x y.val} := by
  simp only [Preserves,Set.ofPred_forall]
  exact .iInter fun S => .iInter fun _ => (chart_support M (insert p S))

theorem on_intersection {Ω I : Type} [MeasurableSpace Ω]
    (m : N Ω) (E : I → Set Ω) (he : ∀ i, MeasurableSet (E i))
    (A : Finset I)
    (hs : ∀ i ∈ A, ∀ u : Table.Map Ω, (∀ x ∈ E i, u x = 0) → N.eval Ω m u = 0)
    (u : Table.Map Ω) (hu : ∀ x, (∀ i ∈ A, x ∈ E i) → u x = 0) :
    N.eval Ω m u = 0 := by
  induction A using Finset.induction_on generalizing u with
  | empty =>
    have h : u = 0 := Table.ext fun x => hu x (by simp)
    rw [h,map_zero]
  | @insert i A _ ih =>
    have h : N.eval Ω m u = N.eval Ω m (restrict (he i) u) := by
      rw [← sub_eq_zero,← map_sub]
      refine hs i (mem_insert_self ..) _ fun x hx => ?_
      change u x - (E i).indicator u x = 0
      rw [Set.indicator_of_mem hx,sub_self]
    rw [h]
    refine ih (fun j hj => hs j (mem_insert_of_mem hj)) _ ?_
    intro x hx
    change (E i).indicator u x = 0
    by_cases hi : x ∈ E i
    · rw [Set.indicator_of_mem hi]
      refine hu _ fun j hj => ?_
      rcases mem_insert.mp hj with rfl|hj
      · exact hi
      exact hx j hj
    exact Set.indicator_of_notMem hi _

theorem retains_all {P : Global.Chart.Rows M n} (hP : Global.Chart.Retains P)
    (p : Cell n) (i : ℕ) (x : Surface.Chart M n) (f : Table.Map (Surface.Chart M n))
    (hf : ∀ y, Preserves M p x.val y.val → f y = 0) :
    N.eval _ (P p i x) f = 0 := by
  let E := fun S : Finset (Cell n) =>
    {y : Surface.Chart M n | M.Valid Cell.center D (insert p S) y.val}
  let A := univ.filter fun S : Finset (Cell n) => M.Valid Cell.center D S x.val
  refine on_intersection _ E (fun S => chart_support M (insert p S)) A
    (fun S hS => hP p i x S (mem_filter.mp hS).2) f ?_
  exact fun y hy => hf y fun S hS => hy S (mem_filter.mpr ⟨mem_univ S,hS⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
