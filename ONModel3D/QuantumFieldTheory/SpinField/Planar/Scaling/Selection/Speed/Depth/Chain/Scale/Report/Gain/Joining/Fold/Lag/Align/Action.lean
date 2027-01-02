module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Common

/-! Transport every ordinary measurement by the recentered drift while the previous slot is fixed. The resulting comparison on each finite logarithmic interval is exact through the requested degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align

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

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem action_step (e : Letter.Experiment K b D p q) (n : ℕ) (P : Family ℕ X Y) :
    ∀ᶠ s in g, ∀ i : ℕ, i ≤ actual w J s → i+1 ≤ actual w J (s+1) →
      Through n ((Ordinary.action R P (i+1) (s+1)).comp (Move.renewal V s))
        (Ordinary.action R P i s) := by
  filter_upwards [slide ha hw hJ hx hr e n,central ha hw hJ hx hr n] with s hs hc i hi hi'
  have he : move (-((i+1:ℕ):ℤ)) (s+1) = move (-(i:ℤ)) s := by unfold move; omega
  have hh : Through n (Actual.Window.direction R (fun _ => -(i:ℤ)) s)
      (Ordinary.argument R s (-(i:ℤ))) := by
    cases i with
    | zero =>
      rw [Nat.cast_zero,neg_zero,Ordinary.argument,ite_eq_left rfl]
      exact hc
    | succ i =>
      rw [Ordinary.argument,ite_eq_right (by omega : -((i+1:ℕ):ℤ) ≠ 0)]
      exact Through.refl _ _
  rw [Ordinary.action,Ordinary.action,he,FormalMultilinearSeries.comp_assoc]
  apply (Through.refl _ _).comp
  rw [Ordinary.argument,ite_eq_right (by omega : -((i+1:ℕ):ℤ) ≠ 0)]
  exact (hs i hi hi').trans hh

theorem action_window (e : Letter.Experiment K b D p q) {J' : ℕ → ℝ}
    (hl : l ≤ g) (hJ' : Depth.Common l w J')
    (hN : ∀ᶠ s in l, actual w J' s ≤ actual w J s)
    (hn : (fun s => w (s+1)) =O[l] w)
    (P : Family ℕ X Y) (k n N b : ℕ) :
    OnWindow l w k n N b (Ordinary.moved (lagCut w J' (Ordinary.action R P)) V n) := by
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have ht := Contact.shifted hw' hJ' le_rfl
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [(action_step ha hw hJ hx hr e n P).filter_mono hl,hN,ht.eventually hN,
    shared hw' hJ' hn b 1,lagCut_pair hw' hJ' hn b 1 (Ordinary.action R P)]
    with s hs hc hd hᵢ hcut x i hi
  have hu := hs i (by omega) (by omega) n le_rfl
  have h₁ := (hcut i (by omega)).1
  have h₂ := (hcut (i+1) (by omega)).2
  rw [Ordinary.moved,Move.transfer,h₁,h₂,hu,sub_self,norm_zero,zero_mul,zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Align
end
