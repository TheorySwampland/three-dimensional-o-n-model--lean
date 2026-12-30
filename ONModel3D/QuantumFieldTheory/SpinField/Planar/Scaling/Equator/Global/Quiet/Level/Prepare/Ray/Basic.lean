module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Density
import Mathlib.Tactic.Positivity

/-! Time-zero traces in the covariance unit, as real square integrable
readings on the ambient law. The uniform slab approximation holds in this
normalization as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open Recovery.Plane (space)
open Rigid.Special.Axis.Margin (fieldLeg fieldLeg_apply slabTest slab_trace_exists slab_trace_real)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M} {ψ : Plane → ℝ}
    {c Δ : ℝ} {Y : Lp ℝ 2 Q.toMeasure}

/-- A normalized plane reading and its representative in the plane record. -/
def RayReading (hm : RepresentsMoments Q M) (c : ℝ) (ψ : Plane → ℝ) (Y : Lp ℝ 2 Q.toMeasure) : Prop :=
  ∃ X, SlabReading hm ψ X ∧ ⇑Y =ᵐ[Q.toMeasure] fun w => c * X w

/-- Real part of an ambient vector in the chosen unit. -/
def realScale (Q : FieldLaw 2) (c : ℝ) : Lp ℂ 2 Q.toMeasure →L[ℝ] Lp ℝ 2 Q.toMeasure :=
  c • Complex.reCLM.compLpL 2 Q.toMeasure

theorem realScale_ae {X : Field 2 → ℝ} {Z : Lp ℂ 2 Q.toMeasure}
    (h : ⇑Z =ᵐ[Q.toMeasure] fun w => (X w : ℂ)) (c : ℝ) :
    ⇑(realScale Q c Z) =ᵐ[Q.toMeasure] fun w => c * X w := by
  rw [realScale,smul_apply]
  filter_upwards [Lp.coeFn_smul c (Complex.reCLM.compLpL 2 Q.toMeasure Z),
    Complex.reCLM.coeFn_compLp' Z,h] with w h₁ h₂ h₃
  rw [h₁,Pi.smul_apply,smul_eq_mul]
  exact congrArg (c * ·) (h₂.trans ((congrArg Complex.re h₃).trans (Complex.ofReal_re _)))

theorem reading_from_leg (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (hm : RepresentsMoments Q M) (f : RealTest) : reading hu f = realScale Q c (fieldLeg hm f) :=
  Lp.ext ((reading_ae hu f).trans
    (realScale_ae (X := fun w => w (componentTest 0 f)) (fieldLeg_apply hm f) c).symm)

theorem exists_ray (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M) (c : ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ Y, RayReading hm c ψ Y := by
  obtain ⟨a,ha,hl⟩ := id hQ
  obtain ⟨Z,hZ⟩ := slab_trace_exists hν hS ha hl hp hQ hm hs hc
  obtain ⟨X,hX,he⟩ := slab_trace_real hm hs hc hZ
  exact ⟨_,X,⟨hs,hc,hX.measurable,Z,hZ,he⟩,realScale_ae he c⟩

namespace RayReading

theorem limit (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (b : RayReading hm c ψ Y) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun m => reading hu (slabTest m hs hc)) atTop (𝓝 Y) := by
  obtain ⟨X,b,he⟩ := b
  obtain ⟨Z,hZ,hx⟩ := b.limit
  rw [show Y = realScale Q c Z.val from Lp.ext (he.trans (realScale_ae hx c).symm)]
  exact (((realScale Q c).continuous.tendsto _).comp hZ).congr fun m => (reading_from_leg hu hm _).symm

/-- The slab resolution needed depends on the radius and height bounds. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hm : RepresentsMoments Q M)
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ (a : ℝ) (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (Z : Lp ℝ 2 Q.toMeasure), RayReading hm c g Z → 0 ≤ a → (∀ x, |g x| ≤ a) →
      (∀ x, R < ‖x‖ → g x = 0) → ‖reading hu (slabTest m hg hgc) - Z‖ ≤ a * ε := by
  let L := realScale Q c
  have hL : 0 < ‖L‖+1 := by positivity
  obtain ⟨N,hN⟩ := slab_uniform hν hS hp hQ hm R (div_pos hε hL)
  filter_upwards [eventually_ge_atTop N] with m hmn a g hg hgc Z hZ ha hb hz
  obtain ⟨X,b,he⟩ := hZ
  obtain ⟨V,hV,hx⟩ := b.limit
  rw [reading_from_leg hu hm,show Z = realScale Q c V.val from Lp.ext (he.trans (realScale_ae hx c).symm),
    ← map_sub]
  refine (L.le_of_opNorm_le (le_add_of_nonneg_right (a := ‖L‖) zero_le_one) _).trans
    ((mul_le_mul_of_nonneg_left (hN m hmn a g hg hgc V ha hb hz hV) hL.le).trans_eq ?_)
  rw [mul_left_comm, mul_div_cancel₀ _ hL.ne']

end RayReading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
