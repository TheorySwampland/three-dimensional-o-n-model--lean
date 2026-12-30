module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Monic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Mirror.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Reconstruction

/-! Reflecting all bumps doubles the word and reads its magnetic
reflection norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt coordinateFieldMirror coordinateFieldMirror_reflect_apply
   coordinateFieldMirror_reflect_isometry)
open FirstZero.Ball (RealWord)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
variable {m : ℕ} {z : Fin m → Location} {a ρ : ℝ}
variable {F : ℕ → Fin m → RealTest} {r : ℕ → ℝ}

private theorem reflected_bump {f : RealTest} {x : Location} {δ : ℝ}
    (hf : IsUnitBumpAt f x δ) :
    IsUnitBumpAt (Collision.Mirror.reflect 0 f) (reverseTime 2 x) δ := by
  have h₁ : Collision.Mirror.reflect 0 f = (coordinateFieldMirror 0).reflectTest f := by
    apply SchwartzMap.ext
    intro y
    rw [Collision.Mirror.reflect_apply, Collision.Mirror.point, mul_zero, Pi.single_zero, sub_zero]
    rfl
  have h₂ : reverseTime 2 x = (coordinateFieldMirror 0).reflect x := by
    funext i
    rw [coordinateFieldMirror_reflect_apply]
    by_cases hi : i = 0 <;> simp [reverseTime, hi]
  rw [h₁, h₂]
  exact hf.reflect_of_isometry (coordinateFieldMirror_reflect_isometry 0)

/-- Tests for the squared reflection norm. -/
def doubled (f : Fin m → RealTest) : Fin (m+m) → RealTest :=
  Fin.append (Collision.Mirror.reflect 0 ∘ f) f

theorem doubled_limit (l : Fin m → Fin 2) (hz : Function.Injective z)
    (hv : ∀ i, z i ∈ ball 0 ρ) (ha : ρ < a) (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ j i, IsUnitBumpAt (F j i) (raised a z i) (r j)) :
    Tendsto (fun j => RealWord g.Q (Fin.append l l) (doubled (F j))) atTop
      (𝓝 (factor g.Q m ^ 2 * pairing g.Q a (monic l z))) := by
  obtain ⟨M, _, hm, hk, _⟩ := Magnetic.reconstructs hν g.raw g.probe g.cluster
  rw [← joint_monic g l hz hv ha]
  refine FirstZero.Ball.word_limit hm.1 hk _
    (doubled_injective (raised_injective hz a) (raised_positive hv ha)) hr ?_
  intro j i
  cases i using Fin.addCases with
  | left k => simpa only [doubled, Fin.append_left, Function.comp_apply] using reflected_bump (hb j k)
  | right k => simpa only [doubled, Fin.append_right] using hb j k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
