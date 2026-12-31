module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Central
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior.Compare

/-! Test the trimmed posterior on a rapidly convergent sequence of
inputs. The growth estimate is only needed for the Gibbs weight. -/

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
open Meet.Restart.Layer (block)

theorem ray_bound (e : Estimates hk) (hh : Homogeneous q) (x : regular hk) (d : Unit →₀ ℕ) :
    Moderate (fun n => (density e (trimmed hk n x)).entry d) := by
  let g : Insertion.Potential Unit hk := fun n d => term d (ray (trimmed hk n x))
  have h₀ (n : ℕ) : g n 0 = 0 := ray_zero _
  refine moderate_entry (h := g) e h₀ (fun a => ?_) d
  by_cases ha : a = Finsupp.single () 1
  · simp only [g,ray,term_ofFn,ha,ite_true]
    exact sumAt_moderate hk hh x (V := innerBox m) (r := radius m)
      (.of_forall (inner_subset m))
  simp only [g,ray,term_ofFn,ha,ite_false]
  exact Moderate.zero hk

theorem test_block {e : Estimates hk} {T : (Unit →₀ ℕ) → Module.End ℝ (regular hk)}
    (he : Screen e) (hh : Homogeneous q) (x : regular hk)
    (ht : LocalTest.Predicts (LocalTest.weight_box e (ray x) (ray_zero x)) cubes.box T)
    (d : Unit →₀ ℕ) :
    Close (fun n => read (density e (trimmed hk n x)) (box n)
      (Meet.Restart.Layer.block hk hh (crop hk n x)) d) (fun _ => T d (Meet.Restart.Layer.block hk hh x)) := by
  have hf := block_close hk hh x
  exact (close_response (fun n => box n) (ray_bound e hh x)
    (hf.moderate (Moderate.const _)) (fun _ => Close.refl _) hf d).trans
      (on_ray he hh x ht _ d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Posterior
end
