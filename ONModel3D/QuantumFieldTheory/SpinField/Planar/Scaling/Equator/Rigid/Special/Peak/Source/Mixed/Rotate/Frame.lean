module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.ShiftSum

/-! A signed change of coordinates acts by its two indexed signs on spin two. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate

open Filter MeasureTheory Metric
open QFTInfra.Foundation (Point)
open Critical NonGaussian Stress.Fixed
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root (CubeAction)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Inner)
open Selection.Network.Mobius.Table
open Selection.Network.Mobius renaming Table → PolynomialTable
open Selection.Network.Eliminate.Origin.Cap
open Equator.Rigid (normalizedKernel)
open Thermal.Infrared.Energy (cut cut_frame)
open scoped Topology

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    (K : Column g) (ρ : CubeAction)


def coefficient (i j : Fin 3) : ℝ :=
  (Stress.direction (ρ.2 i) : ℝ) * Stress.direction (ρ.2 j)

def turn : PolynomialTable →ₐ[ℝ] PolynomialTable :=
  push (cubeMatrix ρ.1 ρ.2).mulVec fun _ => 1

theorem on_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : Fin 3 → Fin 3 → E) (i j : Fin 3) :
    Parity.rotate (cubeMatrix ρ.1 ρ.2) v (ρ.1 i) (ρ.1 j) = coefficient ρ i j • v i j := by
  simp [Parity.rotate,cubeMatrix,coefficient,ite_smul,mul_smul]

theorem clean {r : ℝ} {Z : PolynomialTable} (hZ : Z ∈ Clean (Inner 0 r)) :
    turn ρ Z ∈ Clean (Inner 0 r) := by
  have ho := Chain.cube_ortho ρ.1 ρ.2
  have hi : Function.Injective (cubeMatrix ρ.1 ρ.2).mulVec := by
    intro x y h
    have hh := congrArg (cubeMatrix ρ.1 ρ.2).transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec,ho,Matrix.one_mulVec] using hh
  refine clean_mono ?_ (clean_push (fun _ => 1) hi.injOn hZ)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨fun h => hx.1 (hi (by rw [h,Matrix.mulVec_zero])),?_⟩
  have h := hx.2
  rw [sub_zero] at h
  rw [sub_zero,Planar.Stress.Geometry.radius_mulVec ho]
  exact h

theorem commute (Δ e : ℝ) (Z : PolynomialTable) :
    turn ρ (Traction.scaled Δ e Z) = Traction.scaled Δ e (turn ρ Z) := by
  let Q := (cubeMatrix ρ.1 ρ.2).mulVec
  have he : Q ∘ (fun x : Point 2 => e • x) = (fun x => e • x) ∘ Q :=
    funext fun x => Matrix.mulVec_smul _ _ _
  simp only [turn,Traction.scaled,map_smul,stretch,push_push]
  rw [he]
  simp only [one_mul,mul_one,Q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Rotate
end
