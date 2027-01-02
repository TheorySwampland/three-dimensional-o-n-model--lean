module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Edge

/-! Read each positive step in the same measured trajectory as the base drift. Position zero uses the identity in place of a fitted chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Meet Lag
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Selection.Path Selection.Path.Series

def Forward {X : Type} {E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ℕ) (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (v : Family ℕ X X) : Prop :=
  ∀ n, ∀ᶠ s in l, ∀ i : ℕ, i+1 ≤ actual w J s →
    Align.Through n ((Move.renewal v (s+i)).comp (Ordinary.argument R s (i:ℤ)))
      (Ordinary.argument R s ((i+1:ℕ):ℤ))

open Filter Asymptotics Finset Module Reference Meet Actual
open Meet.Posterior Meet.Resolvent Meet.Trajectory
open Selection.Path Selection.Path.Series
open scoped Topology Classical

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


set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem forward : Forward g w J R V := by
  intro n
  filter_upwards [hJ.contains hw (Recenter.forward ha hw hJ hx hr n) 1,
    Ancestor.Coordinate.Forward.transition hx hr,Align.central ha hw hJ hx hr n]
    with s hf ht hc i hi
  rw [one_mul] at hf
  have hj : (i:ℤ).natAbs ≤ actual w J s := by omega
  have hs := ht (i:ℤ) hj (by omega)
  rw [Row.rows,Row.index,ite_eq_left hj,show move (i:ℤ) s = s+i by unfold move; omega] at hs
  have he : Align.Through n (Move.renewal V (s+i)) ((measured_rows G (s+i)).forward (D.pull K)) :=
    Depth.inside ((show Nat.dist s (s+i) ≤ actual w J s by unfold Nat.dist; omega).trans_lt
      (Nat.cast_lt.mp hf))
  have hm : Align.Through n (Ordinary.argument R s (i:ℤ))
      (Actual.Window.direction R (fun _ => (i:ℤ)) s) := by
    by_cases hz : i = 0
    · subst i
      rw [Nat.cast_zero,Ordinary.argument,ite_eq_left rfl]
      exact hc.symm
    rw [Ordinary.argument,ite_eq_right (by omega : (i:ℤ) ≠ 0)]
    exact Align.Through.refl _ _
  have h := he.comp hm
  rw [hs] at h
  have hq : Ordinary.argument R s ((i+1:ℕ):ℤ) =
      Actual.Window.direction R (fun _ => (i:ℤ)+1) s := by
    rw [Ordinary.argument,ite_eq_right (by omega : ((i+1:ℕ):ℤ) ≠ 0),
      Nat.cast_add,Nat.cast_one]
  rw [hq]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
