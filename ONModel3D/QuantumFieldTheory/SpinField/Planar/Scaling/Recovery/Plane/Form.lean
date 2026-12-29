module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Reflection
public import UniqueCFT.Entropy.Kosaki.GermReflection

/-! The whole time-zero record realizes the reflection form. Both
inclusions in the intersection statement are for completed L²
observations, so no equality of raw sigma-algebras is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane

open Critical Scaling Filter MeasureTheory Submodule
open NonGaussian (betaChi)
open Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane
open UniqueCFT.Entropy.Kosaki
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {μ : FieldLaw 2}
    {z : Spacing → Spacing} {a : ℕ → Spacing}

abbrev recordSpace (μ : FieldLaw 2) := lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure

abbrev halfSpace (μ : FieldLaw 2) (U : Set (QFTInfra.Foundation.Point 2)) :=
  lpMeas ℝ ℝ (info U) 2 μ.toMeasure

instance recordProjection (μ : FieldLaw 2) : (recordSpace μ).HasOrthogonalProjection := by
  let : Fact (zeroRecord ≤ inferInstanceAs (MeasurableSpace (Field 2))) := ⟨zeroRecord_le⟩
  exact inferInstanceAs (lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure).HasOrthogonalProjection

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

include hν hS ha hl hn

theorem common : halfSpace μ future ⊓ halfSpace μ past = recordSpace μ := by
  ext x
  simp only [Submodule.mem_inf,halfSpace,recordSpace,mem_lpMeas_iff_aestronglyMeasurable]
  exact ((markov hν hS ha hl hn).shared x (Lp.memLp x)).symm

theorem separation : GermSeparation (recordSpace μ) (halfSpace μ future) (halfSpace μ past) := by
  intro x hx y hy
  have h := markov hν hS ha hl hn
  have hp := Projection.factor (x := x) (y := y) h (mem_lpMeas_iff_aestronglyMeasurable.mp hx)
    (mem_lpMeas_iff_aestronglyMeasurable.mp hy)
  change ⟪x,y⟫ = ⟪Projection.operator μ.toMeasure h.le x,Projection.operator μ.toMeasure h.le y⟫
  rw [← hp,real_inner_comm (Projection.operator μ.toMeasure h.le y) (Projection.operator μ.toMeasure h.le x),
    Projection.inner h.le y (Projection.range h.le x),real_inner_comm (Projection.operator μ.toMeasure h.le x) y]

theorem fixed (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ recordSpace μ) :
    Projection.pull (mirror_preserving hν hS hl) x = x := by
  have he := Projection.fixed (markov hν hS ha hl hn) (mirror_preserving hν hS hl)
    zeroMirror_twice zeroMirror_lower (fun _ => positive hν hS hl) x
  change Projection.pull _ ((recordSpace μ).starProjection x) = (recordSpace μ).starProjection x at he
  rwa [starProjection_eq_self_iff.mpr hx] at he

theorem reflected {x y : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ halfSpace μ future) (hy : y ∈ halfSpace μ future) :
    ⟪Projection.pull (mirror_preserving hν hS hl) x,y⟫ =
      ⟪(recordSpace μ).starProjection x,(recordSpace μ).starProjection y⟫ := by
  exact (separation hν hS ha hl hn).reflected (fixed hν hS ha hl hn)
    (fun _ hu => mem_lpMeas_iff_aestronglyMeasurable.mpr
      (Projection.pull_read _ zeroMirror_upper (mem_lpMeas_iff_aestronglyMeasurable.mp hu))) hx hy

theorem onto :
    Function.Surjective (fun x : halfSpace μ future =>
      (recordSpace μ).orthogonalProjectionOnto (x : Lp ℝ 2 μ.toMeasure)) :=
  germ_projection_surjective ((common hν hS ha hl hn).symm.le.trans inf_le_left)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane
end
