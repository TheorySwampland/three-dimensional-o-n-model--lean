module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import NonzeroQFT.EuclideanPullback

/-! A rigid motion acts on each center by its affine map and on each
splitting displacement by the orthogonal linear part. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Critical.Interaction (radius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv)
open Filter QFTInfra.Foundation

theorem radius_orthogonal (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Point 2) : radius (Q.mulVec x) = radius x := by
  simp only [radius, sq]
  apply congrArg Real.sqrt
  change dotProduct (Q.mulVec x) (Q.mulVec x) = dotProduct x x
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hQ, Matrix.vecMul_one]

variable {A : Spin} {α Δ : ℝ} {K : Kernel}

theorem euclidean (hl : PairLimit A α K) (hs : SpinRule A Δ) :
    ∀ w : Word, w.Separated → ∀ Q : Matrix (Fin 3) (Fin 3) ℝ,
    Q.transpose * Q = 1 → ∀ b : Point 2,
    K ⟨w.n, w.m, w.p, w.q, fun i => Q.mulVec (w.x i) + b,
      fun j => Q.mulVec (w.y j) + b⟩ = K w := by
  intro w hw Q hQ b
  let f : Point 2 → Point 2 := fun x => Q.mulVec x + b
  let v : Word := ⟨w.n, w.m, w.p, w.q, f ∘ w.x, f ∘ w.y⟩
  have hi : Function.Injective f := fun _ _ h =>
    (rotationPointEquiv Q hQ).injective (add_right_cancel h)
  have hv : v.Separated := by
    obtain ⟨hx, hy, hxy⟩ := Fin.append_injective_iff.mp hw
    exact Fin.append_injective_iff.mpr
      ⟨hi.comp hx, hi.comp hy, fun i j => hi.ne (hxy i j)⟩
  have ht := shrinking_map Q.mulVec (rotationPointEquiv Q hQ).continuous
    (Matrix.mulVec_zero Q) (rotationPointEquiv Q hQ).injective w.m
  refine tendsto_nhds_unique_of_eventuallyEq ((hl v hv).comp ht) (hl w hw) ?_
  filter_upwards [emit_nodup hw] with h hn
  have he : emit v (Q.mulVec ∘ h) = move f (emit w h) := by
    have hy : (f ∘ w.y) + (Q.mulVec ∘ h) = f ∘ (w.y + h) := by
      funext j
      simp only [Pi.add_apply, Function.comp_apply, f, Matrix.mulVec_add]
      exact add_right_comm _ _ _
    simp only [emit, v, hy, tags_move, move_add]
  have hwt : weight α (Q.mulVec ∘ h) = weight α h := by
    simp only [weight, Function.comp_apply, radius_orthogonal Q hQ]
  change read A α v (Q.mulVec ∘ h) = read A α w h
  rw [read, read, he, hwt, hs.euclidean _ hn Q hQ b]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
