module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Align.Slide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Clock.Sample

/-! Read a lower physical layer from any signed visit in the common window. The translated detector is composed once, even when the two central visits are widely separated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Filter Finset Module Reference Meet Actual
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
    ∀ᶠ s in g, ∀ t : ℤ, t.natAbs ≤ actual w J s → ∀ i ≤ actual w J (move t s),
      (t-i).natAbs ≤ actual w J s →
      Through n ((Actual.Window.direction R (fun _ => -(i:ℤ)) (move t s)).comp
        (Lag.Ordinary.argument R s t)) (Actual.Window.direction R (fun _ => t-i) s) := by
  have he := Ancestor.Coordinate.Forward.transition hx hr
  have hp := Lag.Align.central ha hw hJ hx hr n
  filter_upwards [he,hp,hJ.contains hw he 1,hJ.contains hw hp 1,
    hJ.contains hw (Lag.Align.reversible ha e) 1] with s hs hz hv hc hu t ht
  rw [one_mul] at hv hc hu
  have hd : Nat.dist s (move t s) ≤ actual w J s := by unfold Nat.dist move; omega
  have hs' := Depth.inside (hd.trans_lt (Nat.cast_lt.mp hv))
  have hz' := Depth.inside (hd.trans_lt (Nat.cast_lt.mp hc))
  let T := Lag.Ordinary.argument R s t
  have hT : T 0 = 0 := Lag.Ordinary.argument_zero hr.zero s t
  intro i
  induction i with
  | zero =>
    intro _ _
    have ha := hz'.comp (Through.refl n T)
    rw [Through.id hT] at ha
    simp only [Nat.cast_zero,neg_zero,sub_zero]
    apply ha.trans
    by_cases h : t = 0
    · subst t
      unfold T
      rw [Lag.Ordinary.argument,ite_eq_left rfl]
      exact hz.symm
    unfold T
    rw [Lag.Ordinary.argument,ite_eq_right h]
    exact Through.refl n (Actual.Window.direction R (fun _ => t) s)
  | succ i ih =>
    intro hi hj
    let u := t-((i+1:ℕ):ℤ)
    let v := -((i+1:ℕ):ℤ)
    have hv₁ : v.natAbs ≤ actual w J (move t s) := by unfold v; omega
    have hu₁ : u.natAbs ≤ actual w J s := hj
    have he : H (move t s) v = H s u := by
      rw [Row.rows,Row.rows,Row.index,Row.index,ite_eq_left hv₁,ite_eq_left hu₁]
      exact congrArg (measured_rows G) (by unfold move u v; omega)
    have hm : IsUnit (Meet.Posterior.first ((H s u).forward (D.pull K))) :=
      Depth.inside ((Row.index_dist w J s u).trans_lt (Nat.cast_lt.mp hu))
    have h₁ := hs u hu₁ (by unfold u; omega)
    have h₂ := hs' v hv₁ (by unfold v; omega)
    rw [he] at h₂
    have h₃ : ((Actual.Window.direction R (fun _ => v) (move t s)).comp T) 0 = 0 := by
      apply ContinuousMultilinearMap.ext
      intro x
      rw [comp_coeff_zero',Actual.Window.direction_zero hr.zero,_root_.zero_apply,_root_.zero_apply]
    apply Lag.Align.cancel _ hm h₃ (Actual.Window.direction_zero hr.zero _ _)
    rw [← comp_assoc,h₂,h₁,show v+1 = -(i:ℤ) by unfold v; omega,
      show u+1 = t-i by unfold u; omega]
    exact ih (by omega) (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
