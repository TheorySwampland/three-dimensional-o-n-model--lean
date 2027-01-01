module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Shift.Word

/-! Compressed translations at any regular radius obey the disk
relation on the full radial space. The time axis has the negative
sign and the two transverse axes have the positive sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift

open Critical Filter
open QFTInfra.Foundation (Point Config radius)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedKernel)
open Equator.Rigid.Special
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Planar.Recovery.Plane.Footprint (planeLift)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Word state vector vector_eq_state)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ D : ℝ} {n : ℕ} {w : Config 2 n} {r R : Spacing}
    (T : Component Q Δ) (l : Fin n → Fin 2) (z : ℂ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)

open Stress.Insertion.Radial (Regular raised lowered transverse_bound raised_lift lowered_lift
  lift_raw shrink_raw raw P₀ K₀ lin_raw)
open Ward.Exterior (coefficient)
variable {a : ℝ} {x : Config 2 n}

theorem compressed (hT : T.Shear) (hr : r.val + D ≤ R.val) (hD : 0 < D)
    (ha : Regular a) (hx : Good x) (hs : Small x) (i : Fin 3) :
    ⟪Port.column T z D r R,raised K₁ Δ ha.radius i (state K₁ Δ l x)⟫ =
      coefficient D R i * ⟪Port.column T z D r R,lowered K₁ Δ ha.radius i (state K₁ Δ l x)⟫ := by
  have hc := T.system.geometry.conformal
  have hb := T.system.geometry.bounded
  let b := hx.word l
  have he : state K₁ Δ l x = vector K₁ Δ b := (vector_eq_state K₁ Δ b).symm
  have ht : Small (a • x) := by
    intro k
    rw [Pi.smul_apply,Stress.Geometry.radius_smul ha.radius.1.le]
    exact (mul_le_of_le_one_left (show 0 ≤ radius (x k) from Real.sqrt_nonneg _)
      ha.radius.2).trans_lt (hs k)
  rw [he,← lift_raw,raised_lift hc hb (transverse_bound hc hb) ha,
    lowered_lift hc hb (transverse_bound hc hb) ha,shrink_raw,map_smul,map_smul,
    real_inner_smul_right,real_inner_smul_right,P₀,K₀,lin_raw,lin_raw,
    mul_left_comm (coefficient D R i)]
  exact congrArg (Stress.Insertion.Radial.energy Δ n a * ·)
    (word T l z hT hr hD (hx.shrink ha.radius.1 ha.radius.2) ht i)

theorem law (hT : T.Shear) (hr : r.val + D ≤ R.val) (hD : 0 < D)
    (ha : Regular a) (i : Fin 3) (v : space Q Δ) :
    ⟪Port.column T z D r R,raised K₁ Δ ha.radius i v⟫ =
      coefficient D R i * ⟪Port.column T z D r R,lowered K₁ Δ ha.radius i v⟫ := by
  let b := Port.column T z D r R
  have he : (raised K₁ Δ ha.radius i).adjoint b =
      coefficient D R i • (lowered K₁ Δ ha.radius i).adjoint b := by
    apply ext T.system
    intro m k u hu hs
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_smul_left,
      ContinuousLinearMap.adjoint_inner_left]
    exact compressed T k z hT hr hD ha hu hs i
  rw [← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.adjoint_inner_left,
    ← real_inner_smul_left]
  exact congrArg (fun x => ⟪x,v⟫) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Shift
end
