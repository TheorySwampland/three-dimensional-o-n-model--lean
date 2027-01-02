module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Push

/-! The quarter transport of a vacuum-preserving motion keeps the vacuum coefficient and commutes with every compatible symmetry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate Translation)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (expect_apply Conjugation)
open Set Filter Metric
open scoped Topology InnerProductSpace Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {U V : Motion H} {B : VonNeumannAlgebra H}
    {Ω x z : H} {T : Translation H}

open Carry (push apply_push send send_val move move_quarter)
variable (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V B ≤ B)

theorem vacuum_read (X : Row.self B) :
    ⟪Row.quarter u v X,Ω⟫_ℂ = ⟪Ω,X.val Ω⟫_ℂ :=
  (Quarter.vacuum_pair u v X.property.1).symm.trans (expect_apply ..)

theorem push_vacuum (hz : z ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure) :
    ⟪push u v u v hv hi z,Ω⟫_ℂ = ⟪z,Ω⟫_ℂ := by
  have hc : IsClosed {z : H | ⟪push u v u v hv hi z,Ω⟫_ℂ = ⟪z,Ω⟫_ℂ} :=
    isClosed_eq ((push u v u v hv hi).continuous.inner continuous_const)
      (continuous_id.inner continuous_const)
  refine closure_minimal ?_ hc hz
  rintro _ ⟨X,rfl⟩
  change ⟪push u v u v hv hi (Row.quarter u v X),Ω⟫_ℂ = ⟪Row.quarter u v X,Ω⟫_ℂ
  rw [apply_push,vacuum_read,vacuum_read,send_val hv,← V.inner_map_map Ω (X.val Ω),hv]

theorem push_move (hu : U Ω = Ω) (he : conjugate U B = B)
    (h : ∀ x, U (V x) = V (U x))
    (hz : z ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure) :
    U (push u v u v hv hi z) = push u v u v hv hi (U z) := by
  let L := push u v u v hv hi
  have hc : IsClosed {z : H | U (L z) = L (U z)} :=
    isClosed_eq (U.continuous.comp L.continuous) (L.continuous.comp U.continuous)
  refine closure_minimal ?_ hc hz
  rintro _ ⟨X,rfl⟩
  change U (L (Row.quarter u v X)) = L (U (Row.quarter u v X))
  unfold L
  rw [apply_push,move_quarter u v u v he hu X,apply_push]
  have h₁ := Scalar.move u v u v he hu (Row.quarter_reach u v (send hi X))
  have h₂ := Row.quarter_reach u v (send hi (Carry.move he X))
  have hx : (Carry.move he X).val Ω = U (X.val Ω) := by
    change U (X.val (U.symm Ω)) = _
    rw [U.symm_apply_eq.mpr hu.symm]
  rw [send_val hv,h] at h₁
  rw [send_val hv,hx] at h₂
  exact Scalar.unique (V := fun t => (unitary (standard u v) t).toLinearIsometry)
    (fun _ => motion_zero ..) (half_pos Real.pi_pos) h₁ h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Centered
end
