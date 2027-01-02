module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Pin

/-! Every overlapping lag uses the same measured row at its physical time. Cancel its invertible first coefficient one edge at a time, keeping the full higher jet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align

open Filter Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open scoped Topology Ring Classical

variable {A X ι : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype ι]
    {g l : Filter ℕ} {m : ℕ} {K : Channel m A} {q : Letters A}
    {Z : ℕ → ℤ → Letters A} {b : Module.Basis ι ℝ X} {D : Detector A X}
    {p : Letter.Pattern A → MvPowerSeries ι ℝ} {S : ℕ → ℕ}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {Z₀ : ∀ s i, Reading.Sample (Test.tests A) (Z s i)}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {w J : ℕ → ℝ}
    [DecidableEq ι] [g.NeBot]

open Meet.Weight (actual)

local notation "B₀" => (Test.tests A)
local notation "M" => Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders B₀) D
local notation "H" => Row.rows w J (measured_rows G)
local notation "t" => Row.base Z₀ H (D.pull K)
local notation "V" => Meet.Posterior.Base.drift t M R

variable (ha : Ray.Aligned g Z b D p G) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hx : Label.Exact g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K)) R)
    (hr : Compare.Response g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)
include ha hw hJ hx hr

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open FormalMultilinearSeries (comp_assoc comp_coeff_zero')

theorem slide (e : Letter.Experiment K b D p q) (n : ℕ) :
    ∀ᶠ s in g, ∀ i : ℕ, i ≤ actual w J s → i+1 ≤ actual w J (s+1) →
      Through n ((Actual.Window.direction R (fun _ => -((i+1:ℕ):ℤ)) (s+1)).comp (Move.renewal V s))
        (Actual.Window.direction R (fun _ => -(i:ℤ)) s) := by
  have hnext := Contact.shifted hw hJ le_rfl
  have htrans := Ancestor.Coordinate.Forward.transition hx hr
  have hunit := hJ.contains hw (reversible ha e) 1
  have hreal := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  filter_upwards [hnext.eventually (central ha hw hJ hx hr n),successor ha hw hJ hx hr n,
    htrans,hnext.eventually htrans,hunit,hreal.eventually_ge_atTop 1] with s hc hs ht hu hv h₀
  rw [one_mul] at hv

  have hf (i : ℕ) (hi : i ≤ actual w J s) (hi' : i+1 ≤ actual w J (s+1))
      (h : Through n ((Actual.Window.direction R (fun _ => -(i:ℤ)) (s+1)).comp (Move.renewal V s))
        (Actual.Window.direction R (fun _ => -(i:ℤ)+1) s)) :
      Through n ((Actual.Window.direction R (fun _ => -((i+1:ℕ):ℤ)) (s+1)).comp (Move.renewal V s))
        (Actual.Window.direction R (fun _ => -(i:ℤ)) s) := by
    let j : ℤ := -(i:ℤ)
    let j' : ℤ := -((i+1:ℕ):ℤ)
    have hj : j.natAbs ≤ actual w J s := by unfold j; omega
    have hj' : j'.natAbs ≤ actual w J (s+1) := by unfold j'; omega
    have hp : j'+1 = j := by unfold j' j; omega
    have he : H (s+1) j' = H s j := by
      rw [Row.rows,Row.rows,Row.index,Row.index,ite_eq_left hj',ite_eq_left hj]
      exact congrArg (measured_rows G) (by unfold move; omega)
    have hr₀ : IsUnit (Meet.Posterior.first ((H s j).forward (D.pull K))) :=
      Depth.inside ((Row.index_dist w J s j).trans_lt (Nat.cast_lt.mp hv))
    have ht₀ := ht j hj (by unfold j; omega)
    have ht₁ := hu j' hj' (by unfold j'; omega)
    rw [he,hp] at ht₁
    have hz : ((Actual.Window.direction R (fun _ => j') (s+1)).comp (Move.renewal V s)) 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro x
      rw [comp_coeff_zero',Actual.Window.direction_zero hr.zero,_root_.zero_apply,_root_.zero_apply]
    apply cancel _ hr₀ hz (Actual.Window.direction_zero hr.zero _ _)
    rw [← comp_assoc,ht₁,ht₀]
    exact h
  intro i
  induction i with
  | zero =>
    intro hi hi'
    apply hf 0 hi hi'
    have h := hc.comp (Through.refl n (Move.renewal V s))
    rw [Through.id (Move.renewal_zero V s)] at h
    simpa only [Nat.cast_zero,neg_zero,zero_add] using h.trans hs
  | succ i ih =>
    intro hi hi'
    apply hf (i+1) hi hi'
    rw [show -((i+1:ℕ):ℤ) + 1 = -(i:ℤ) by omega]
    exact ih (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align
end
