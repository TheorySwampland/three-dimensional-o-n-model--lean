module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Definition

/-! An arrival state as a finite medium. Its readings from the active vertex and its readings between two local windows are joint readings of the medium. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter QFTInfra.Foundation
open Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Threshold
open Height.Wave (Space)
open State (Window Arrival place potential)
open scoped ENNReal Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v : ℕ} {S : Arrival} {l : List (Space → ℝ)}
  {f a b : Space → ℝ}

/-- The medium of an arrival state at the scale 2^v. -/
@[reducible] def medium (hν : IsFreeBoundaryState betaChi ν) (v : ℕ) (S : Arrival) (hq : 0 ≤ S.q) : Medium where
  I := ↥S.box
  E := ↥(XY.Current.internalBonds S.box)
  graph := S.graph
  q := S.q
  nonneg := hq
  place := fun x => place v S.o x.val
  volume := ((2:ℝ)^v)^3
  unit := axial ν (2^v)
  time := Qualification.amplitude ν (2^v)
  volume_pos := by positivity
  unit_pos := Harmonic.Pair.positive hν .magnetic _
  time_pos := Qualification.amplitude_pos hν _

/-- The active vertex divided by the row mass of the panel. -/
def active (v : ℕ) (S : Arrival) (x : ↥S.box) : ℝ := if x = S.a then (S.row v)⁻¹ else 0

theorem active_nonneg (hr : 0 < S.row v) (x : ↥S.box) : 0 ≤ active v S x := by
  unfold active
  split_ifs
  exacts [(inv_pos.mpr hr).le,le_rfl]

theorem reading_joint (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) :
    Flow.reading S ν v l f = (medium hν v S hq).joint (active v S) l
      fun x => f (place v S.o x.val) := by
  change _ = ∑ x : ↥S.box, active v S x * ∑ y : ↥S.box, f (place v S.o y.val) *
    ∫ t, Flow.clocks S ν v l (t 0) ∂Marked.law S.graph S.q x y
  rw [Finset.sum_eq_single_of_mem S.a (Finset.mem_univ _) fun x _ hx => by
    rw [active,ite_eq_right hx,zero_mul],active,ite_eq_left rfl,Flow.reading,div_eq_inv_mul]

theorem between_joint (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) :
    Full.between S ν v l a b / (((2:ℝ)^v)^6 * axial ν (2^v)) = (medium hν v S hq).joint
      (fun x => a (place v S.o x.val) / ((((2:ℝ)^v)^3)^2 * axial ν (2^v))) l
        fun x => b (place v S.o x.val) := by
  rw [Medium.joint,Full.between,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← pow_mul]
  change _ = _ / _ * (b (place v S.o y.val) *
    ∫ t, Flow.clocks S ν v l (t 0) ∂Marked.law S.graph S.q x y)
  ring

variable {U V : Space → ℝ} {k : Measure Space} {g : Point 2 → ℝ} {α : ℝ}

theorem kernel_congr (h : ∀ x, x ≠ 0 → U x = V x) (x : Space) (F : Space → ℝ) :
    (∫ y, U (x-y) * F y) = ∫ y, V (x-y) * F y := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) x)] with y hy
  rw [h _ (sub_ne_zero.mpr fun h => hy h.symm)]

theorem tail_congr (h : ∀ x, x ≠ 0 → U x = V x) (l : List (Space → ℝ)) (f : Space → ℝ) :
    Flow.tail U l f = Flow.tail V l f := by
  induction l with
  | nil => exact funext fun x => kernel_congr h x f
  | cons φ l ih =>
    funext x
    simp only [Flow.tail,ih,mul_assoc]
    exact kernel_congr h x fun y => φ y * Flow.tail V l f y

theorem ordered_congr (h : ∀ x, x ≠ 0 → U x = V x) (l : List (Space → ℝ)) (f : Space → ℝ) :
    Flow.ordered U k l f = Flow.ordered V k l f := by
  cases l with
  | nil => rfl
  | cons φ l => simp only [Flow.ordered,tail_congr h]

theorem bridged_congr (h : ∀ x, x ≠ 0 → U x = V x) (hU : State.Bridged U) : State.Bridged V := by
  intro w a b r hw ha hb
  obtain ⟨ρ,hρ,hz,hm⟩ := hU w a b r hw ha hb
  refine ⟨ρ,hρ,hz,fun j => ?_⟩
  rw [← tail_step V w b j,← tail_congr h,tail_step U w b j]
  exact hm j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
