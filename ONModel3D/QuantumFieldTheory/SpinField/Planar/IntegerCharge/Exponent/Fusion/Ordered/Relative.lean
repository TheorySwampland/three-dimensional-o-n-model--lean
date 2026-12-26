module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Setup

/-! Cancel the scaling factors in the ordered three-factor formula. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered

open Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open Quad (d)
open Gram (physical g f b)
open Estimate
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

variable {H p s t q C B : ℝ} {P Q T U : Pair}

def charge (Δ H B : ℝ) := 8 * ratio Δ (spread H) * B^3

theorem relative {A L N R x y w v a c e : ℝ}
    (hL : 0 < L) (hN : 0 < N) (hR : 0 < R)
    (hw : 0 ≤ w) (hw' : w ≤ B*N) (he : |v - x*y| ≤ 8*A*B^2*e*L*R)
    (hx : x = L*a) (hy : y = R*c) {b' : ℝ} (hb : w = N*b') :
    |w*v/(L*N*R)-a*b'*c| ≤ 8*A*B^3*e := by
  have heq : w*v/(L*N*R)-a*b'*c = w*(v-x*y)/(L*N*R) := by
    rw [hx,hy,hb]
    field_simp
  have hpos := mul_pos (mul_pos hL hN) hR
  rw [heq,abs_div,abs_of_pos hpos,div_le_iff₀ hpos,abs_mul,abs_of_nonneg hw]
  refine (mul_le_mul hw' he (abs_nonneg _) (hw.trans hw')).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered
end
