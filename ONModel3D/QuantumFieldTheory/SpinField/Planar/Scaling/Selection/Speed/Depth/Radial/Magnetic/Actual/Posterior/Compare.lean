module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Cutoff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.AllMoment

/-! Compare the trimmed posterior in a box of radius n to the
standard prediction. The exhaustion starts at the empty set, so
the trimmed observation is the stage with level n+1. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior

open Finset Filter MeasureTheory Reference Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular times finite_step)
open Cylinder (inject)
open Actual.Reverse (Test lift)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Chain.Scale.Report.Gain.Carrier
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m s k n : ℕ} {K : Channel (width m) A} {hk : K.push q = q}

open Insertion
open Meet.Restart.Layer (potential)

variable {e : Estimates hk} {h : Insertion.Row Unit hk} {T : (Unit →₀ ℕ) → Module.End ℝ (regular hk)}

theorem compare (he : Screen e) (hh : Homogeneous q) (h₀ : h 0 = 0)
    (ht : LocalTest.Predicts (finiteWeights e h h₀) cubes.box T)
    (f : regular hk) (d : Unit →₀ ℕ) :
    Close (fun n => read (Insertion.exponential e (trimTable hk h) (table_zero h₀) n) (box n) f d)
      (fun _ => T d f) := by
  let s := shell hk hh h h₀
  have hr (n : ℕ) : n ≤ id n ∧ id n ≤ n+1 := ⟨le_rfl,Nat.le_succ _⟩
  have h₁ := s.compare (Stage.plain Unit hk id hr) he hh h₀ f d
  rw [Stage.plain_eq e h₀ id hr] at h₁
  exact (table_close hh e h₀ f d).symm.trans
    (h₁.trans (he.close_input hh ht.approaches (Close.refl (fun _ => f)) d))

theorem on_ray (he : Screen e) (hh : Homogeneous q) (x : regular hk)
    (ht : LocalTest.Predicts (LocalTest.weight_box e (ray x) (ray_zero x)) cubes.box T)
    (f : regular hk) (d : Unit →₀ ℕ) :
    Close (fun n => read (density e (trimmed hk n x)) (box n) f d) (fun _ => T d f) := by
  let h := fun d => term d (ray x)
  have h₀ : h 0 = 0 := ray_zero x
  have hw (n : ℕ) : Insertion.exponential e (trimTable hk h) (table_zero h₀) n =
      density e (trimmed hk n x) := by
    refine boltzmann_eq e (u := trimTable hk h n) (v := fun d => term d (ray (trimmed hk n x))) ?_
    funext a
    simp only [trimTable,h,ray,term_ofFn]
    split
    · rfl
    exact sumAt_zero hk _ _
  have h₁ := compare (h := h) (T := T) he hh h₀ ht f d
  simp_rw [hw] at h₁
  exact h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
