module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Action

/-! Every lower edge is precisely the drift at the earlier physical time through a prescribed order. At lag zero the argument is the exact identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter

open Filter Meet
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Selection.Path Selection.Path.Series

def Follows {X : Type} {E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter ℕ) (w J : ℕ → ℝ) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (v : Family ℕ X X) : Prop :=
  ∀ n, ∀ᶠ s in l, ∀ i : ℕ, i+1 ≤ actual w J s →
    Align.Through n ((Move.renewal v (s-(i+1))).comp
      (Ordinary.argument R s (-((i+1:ℕ):ℤ)))) (Ordinary.argument R s (-(i:ℤ)))

open Filter Asymptotics Finset Module Reference Meet Actual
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



theorem forward (n : ℕ) :
    ∀ᶠ s in g, Align.Through n (Move.renewal V s) ((measured_rows G s).forward (D.pull K)) := by
  have htop := (Residue.Depth.room_limit hw (Contact.room hw hJ.nonneg hJ.room)).2
  filter_upwards [Align.central ha hw hJ hx hr n, Align.successor ha hw hJ hx hr n,
    Ancestor.Coordinate.Forward.transition hx hr,htop.eventually_ge_atTop 1]
    with s hc hs ht htop
  have h₀ := ((Align.Through.refl n ((measured_rows G s).forward (D.pull K))).comp hc)
  rw [FormalMultilinearSeries.comp_id] at h₀
  have h₁ := ht 0 (by simp) (by simpa using htop)
  rw [Row.rows,Row.index,ite_eq_left (by simp : (0:ℤ).natAbs ≤ actual w J s),
    show move 0 s = s by unfold move; omega,zero_add] at h₁
  rw [h₁] at h₀
  exact hs.trans h₀

theorem follows : Follows g w J R V := by
  intro n
  filter_upwards [hJ.contains hw (forward ha hw hJ hx hr n) 1,
    Ancestor.Coordinate.Forward.transition hx hr,Align.central ha hw hJ hx hr n]
    with s hf ht hc i hi
  rw [one_mul] at hf
  let j := -((i+1:ℕ):ℤ)
  have hj : j.natAbs ≤ actual w J s := by unfold j; omega
  have h₁ := ht j hj (by unfold j; omega)
  rw [Row.rows,Row.index,ite_eq_left hj,
    show move j s = s-(i+1) by unfold j move; omega,show j+1 = -(i:ℤ) by unfold j; omega] at h₁
  have h₂ : Align.Through n (Move.renewal V (s-(i+1))) ((measured_rows G (s-(i+1))).forward (D.pull K)) :=
    Depth.inside ((show Nat.dist s (s-(i+1)) ≤ actual w J s by unfold Nat.dist; omega).trans_lt
      (Nat.cast_lt.mp hf))
  have h₃ := h₂.comp (Align.Through.refl n (Actual.Window.direction R (fun _ => j) s))
  rw [h₁] at h₃
  rw [Ordinary.argument,ite_eq_right (by omega : -((i+1:ℕ):ℤ) ≠ 0)]
  refine h₃.trans ?_
  cases i with
  | zero =>
    rw [Nat.cast_zero,neg_zero,Ordinary.argument,ite_eq_left rfl]
    exact hc
  | succ i =>
    rw [Ordinary.argument,ite_eq_right (by omega : -((i+1:ℕ):ℤ) ≠ 0)]
    exact Align.Through.refl _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Recenter
end
