module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide

/-! Compare two visits whose centers can differ by many steps. Use the one forward displacement, so there is no product of one-step interpolation constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift

open Filter Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open scoped Topology _root_.Ring Classical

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

local notation "H" => Row.rows w J (measured_rows G)

variable (ha : Ray.Aligned g Z b D p G) (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    (hx : Label.Exact g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K)) R)
    (hr : Compare.Response g (actual w J) (Row.base Z₀ (Row.rows w J (measured_rows G)) (D.pull K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)
include ha hw hJ hx hr

set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

open FormalMultilinearSeries (comp_assoc comp_coeff_zero')

open Lag.Align (Through)

theorem align (e : Letter.Experiment K b D p q) (n : ℕ) :
    ∀ᶠ s in g, ∀ t ≤ actual w J s, ∀ i ≤ actual w J (s+t),
      ((t:ℤ)-i).natAbs ≤ actual w J s →
      Through n ((Actual.Window.direction R (fun _ => -(i:ℤ)) (s+t)).comp
        (Actual.Window.direction R (fun _ => (t:ℤ)) s))
        (Actual.Window.direction R (fun _ => (t:ℤ)-i) s) := by
  have ht := Ancestor.Coordinate.Forward.transition hx hr
  have hc := hJ.contains hw (Lag.Align.central ha hw hJ hx hr n) 1
  have hu := hJ.contains hw (Lag.Align.reversible ha e) 1
  filter_upwards [ht,hJ.contains hw ht 1,hc,hu] with s hs hv hw' hu' t h₀
  rw [one_mul] at hv hw' hu'
  have hdist : Nat.dist s (s+t) ≤ actual w J s := by unfold Nat.dist; omega
  have hs' := Depth.inside (hdist.trans_lt (Nat.cast_lt.mp hv))
  have hz := Depth.inside (hdist.trans_lt (Nat.cast_lt.mp hw'))
  let T := Actual.Window.direction R (fun _ => (t:ℤ)) s
  have hT : T 0 = 0 := Actual.Window.direction_zero hr.zero _ _
  intro i
  induction i with
  | zero =>
    intro _ _
    have he := hz.comp (Through.refl n T)
    rw [Through.id hT] at he
    simpa only [Nat.cast_zero,neg_zero,sub_zero] using he
  | succ i ih =>
    intro hi hj
    let u := (t:ℤ)-((i+1:ℕ):ℤ)
    let v := -((i+1:ℕ):ℤ)
    have hv₁ : v.natAbs ≤ actual w J (s+t) := by unfold v; omega
    have hu₁ : u.natAbs ≤ actual w J s := hj
    have hu₂ : (u+1).natAbs ≤ actual w J s := by unfold u; omega
    have he : H (s+t) v = H s u := by
      rw [Row.rows,Row.rows,Row.index,Row.index,ite_eq_left hv₁,ite_eq_left hu₁]
      exact congrArg (measured_rows G) (by unfold move u v; omega)
    have hm : IsUnit (Meet.Posterior.first ((H s u).forward (D.pull K))) :=
      Depth.inside ((Row.index_dist w J s u).trans_lt (Nat.cast_lt.mp hu'))
    have h₁ := hs u hu₁ hu₂
    have h₂ := hs' v hv₁ (by unfold v; omega)
    rw [he] at h₂
    have h₃ : ((Actual.Window.direction R (fun _ => v) (s+t)).comp T) 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro x
      rw [comp_coeff_zero',Actual.Window.direction_zero hr.zero,_root_.zero_apply,_root_.zero_apply]
    apply Lag.Align.cancel _ hm h₃ (Actual.Window.direction_zero hr.zero _ _)
    rw [← comp_assoc,h₂,h₁,show v+1 = -(i:ℤ) by unfold v; omega,
      show u+1 = (t:ℤ)-i by unfold u; omega]
    exact ih (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Shift
end
