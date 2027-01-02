module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Stability
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Realization

/-! Choose one sequence of bounded cylinders for each annulus. At a fixed index use exactly the same cylinder in each prefix containing that annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Division (UnitTest)
open Finset
variable {c : Strip T} {n j k : ℕ}

structure Draw (μ : FieldLaw 2) (c : Strip T) where
  test : ℕ → ℕ → Φ → ℝ
  localize : ∀ n j, j < c.count → Exterior.Cylinder (region (c.radius j)) (test n j)
  tracks : ∀ j, j < c.count → Approx μ (c.test j) (fun n => test n j)

def draw (μ : FieldLaw 2) (c : Strip T) : Draw μ c := by
  have hs (j : Fin c.count) : Measurable[Magnetic.info (region (c.radius j))] (c.test j) :=
    (c.annular j j.isLt).mono (Magnetic.info_mono Set.inter_subset_left) le_rfl
  choose F hf ht using fun j : Fin c.count => approximate μ (hs j) (c.range j j.isLt)
  refine ⟨fun n j => if h : j < c.count then F ⟨j,h⟩ n else 0,?_,?_⟩
  · intro n j hj
    rw [dite_eq_left hj]
    exact hf ⟨j,hj⟩ n
  intro j hj
  simpa only [dite_eq_left hj] using ht ⟨j,hj⟩

namespace Draw

variable (w : Draw μ c)

theorem prefix_limit (hj : j < c.count) :
    Approx μ (history c.test j) (fun n => history (w.test n) j) :=
  Approx.product (D := range (j+1)) (g := w.test)
    (fun i hi => w.tracks i (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hj))

theorem prefix_bound (n : ℕ) (hj : j < c.count) :
    UnitTest (history (w.test n) j) :=
  (w.prefix_limit hj).bounded n

theorem prefix_continuous (n : ℕ) (hj : j < c.count) :
    Continuous (history (w.test n) j) :=
  continuous_finsetProd _ fun i hi => (w.localize n i
    (lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hj)).continuous

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
