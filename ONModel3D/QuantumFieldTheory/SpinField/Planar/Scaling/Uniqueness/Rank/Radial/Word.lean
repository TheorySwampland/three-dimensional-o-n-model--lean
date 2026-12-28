module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Threshold.Transport.Cut.Detect

/-! Magnetic words determine vectors in the radial space.
One heat step changes the coefficient and the marked points explicitly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial

open Critical MeasureTheory
open NonGaussian (betaChi)
open Thermal
open Thermal.Crossing (Spectrum)
open Selection.Threshold Selection.Threshold.Transport
open Stress Stress.Insertion.Radial
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {hS : IsRawField S}
    {Δ : ↥(clusterLaws ν S p) → ℝ} {σ : ↥(clusterLaws ν S p) → Spectrum}
    (d : ∀ x : ↥(clusterLaws ν S p), Bond.Radial x.val (Δ x) (σ x))

def atom (x : ↥(clusterLaws ν S p)) (a : Word) : H d x :=
  vector (magneticExtension (d x).K) (Δ x) a

theorem detects (x : ↥(clusterLaws ν S p)) (C : Submodule ℝ (H d x)) (r : ℝ) :
    Cut.Detects (step d x) r C (atom d x) := by
  intro v _ hv
  apply inner_vector_ext
  intro a
  rw [inner_zero_left, real_inner_comm]
  exact hv a

theorem step_atom (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (x : ↥(clusterLaws ν S p)) (a : Word) :
    step d x (atom d x a) =
      energy (Δ x) a.length (Real.exp (-1)) • atom d x (unit_time.word a) := by
  obtain ⟨u,hu⟩ := (realizes_iff hν hS hp).mp x.property
  have hc := Dose.Sphere.conformal (d x) hν hS hp hu
  have ho := Dose.Sphere.orbit (d x) hν hS hp hu
  unfold step atom
  rw [← lift_raw _ _ a,flow_lift hc ho unit_time,← lift_shrink _ _ unit_time,
    shrink_raw,map_smul,lift_raw]

/-- The scalar of an iterated heat step is read using only the
varying dimension and a fixed word with shrunken arguments. -/
theorem iterate_atom (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hd : Continuous Δ) (n : ℕ) (a : Word) :
    ∃ (b : Word) (c : ↥(clusterLaws ν S p) → ℝ), Continuous c ∧
      ∀ x, (step d x ^ n) (atom d x a) = c x • atom d x b := by
  induction n generalizing a with
  | zero => exact ⟨a,fun _ => 1,continuous_const,fun _ => by simp⟩
  | succ n ih =>
    obtain ⟨b,c,hc,he⟩ := ih (unit_time.word a)
    let t := Real.exp (-1)
    have hu : Continuous (fun x => energy (Δ x) a.length t) :=
      (continuous_const.rpow hd (fun _ => Or.inl (Real.exp_pos _).ne')).pow _
    refine ⟨b,_,hu.mul hc,fun x => ?_⟩
    rw [pow_succ]
    change (step d x ^ n) (step d x (atom d x a)) =
      (energy (Δ x) a.length t * c x) • atom d x b
    rw [step_atom d hν hS hp,map_smul,he,smul_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial
end
