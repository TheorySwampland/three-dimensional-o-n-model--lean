module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion.Parts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sparse.Descend

/-! A Ward identity on real windows determines the exact
directional derivative of every separated magnetic kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

open FirstZero.Ball (integrate Separate)
open Collision.Split (bump)

def Windows (Q : FieldLaw 2) (F : Entries) : Prop :=
  ∀ {n : ℕ} (l : Fin n → Fin 2) (v : Velocity), Solenoidal v →
    ∀ (u : Config 2 n) (f : Fin n → RealTest), Separate f → (∀ k, HasCompactSupport ⇑(f k)) →
      (∀ k i, ∀ x ∈ tsupport ⇑(f k), v i =ᶠ[𝓝 x] fun _ => u k i) →
        integrate (force F l v) f =
          -(∫ z, Equator.Magnetic.kernel Q n l z *
            fderiv ℝ (fun w : Config 2 n => ∏ k, f k (w k)) z u)

theorem Windows.ward {S : LatticeFamily} {Q : FieldLaw 2} {F : Entries} (h : Windows Q F)
    (hS : IsRawField S) (hQ : Q ∈ family S) (hf : Regular F) : Ward Q F := by
  obtain ⟨_,_,_,_,ha⟩ := Sparse.reconstructs hS hQ
  intro n l v hv y u hy
  have hk : ContDiffOn ℝ 1 (Equator.Magnetic.kernel Q n l) {z | Function.Injective z} :=
    fun z hz => (ha n l z hz).contDiffAt.contDiffWithinAt
  have he := tendsto_nhds_unique_of_eventuallyEq (force_bump_limit hf l hv hy)
    (bump_derivative_limit hy.1 hk u)
    ((eventually_bumps hy).mono fun j hj =>
      h l v hv u (fun k => bump (y k) j) hj.1 hj.2.1 hj.2.2)
  rw [he]
  exact Stress.Insertion.Radial.through (ha n l y hy.1).differentiableAt u

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Motion
end
