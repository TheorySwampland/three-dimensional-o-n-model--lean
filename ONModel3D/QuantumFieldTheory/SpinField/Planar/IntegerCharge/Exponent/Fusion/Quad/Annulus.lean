module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Setup

/-! Dividing by two propagators based at the same anchor gives a
triangle inequality. Its cost on successive annuli sums geometrically
since the charge ratio has a positive excess exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad

open Critical Critical.Interaction Scaling Scaling.Collision NonGaussian Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}

def Annular (ν : State) (z : UnitFn) (Δ α C : ℝ) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ {x y u v : Point 2}, d x y ≤ r/2 →
    r ≤ d x u → d x u ≤ 2*r → r ≤ d x v → d x v ≤ 2*r →
    D ν z Δ x y u v ≤ C * (d x y / r) ^ α

def Single (ν : State) (z : UnitFn) (Δ α C : ℝ) : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ {x y u v : Point 2}, d x y ≤ r/2 → r ≤ d x u → r ≤ d x v →
    F ν z x y u v ≤ C * (d x y/r)^α * (powerKernel Δ x u * powerKernel Δ x v)

theorem absorb {C r s : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 ≤ s) :
    C * (s/r)^α + C / (1 - (1/2:ℝ)^α) * (s/(2*r))^α =
      C / (1 - (1/2:ℝ)^α) * (s/r)^α := by
  have hlt := Real.rpow_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) hα
  have he : (1/2 : ℝ) * (s/r) = s/(2*r) := by ring
  rw [← he, Real.mul_rpow (by norm_num) (div_nonneg hs hr.le)]
  field_simp [(sub_pos.mpr hlt).ne']
  ring

theorem pay_annulus {C r a b L M t : ℝ} (hr : 0 < r) (hC : 0 < C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 4*r) (hp : 0 < α)
    (hL : (2*r)^(-2*Δ) ≤ L) (hM : (2*r)^(-2*Δ) ≤ M)
    (h : t ≤ C * r^(-2*(2*Δ+α)) * a^α * b^α) :
    t / (L*M) ≤ C * (4:ℝ)^α / ((2:ℝ)^(-2*Δ))^2 * (a/r)^α := by
  have ht : 0 < (2*r)^(-2*Δ) := by positivity
  have ht' := mul_pos (ht.trans_le hL) (ht.trans_le hM)
  rw [div_le_iff₀ ht']
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hb' hp.le)
    (by positivity : 0 ≤ C * r^(-2*(2*Δ+α)) * a^α)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul hL hM ht.le (ht.le.trans hL)) (by positivity))
  have he : r^(-2*(2*Δ+α)) = r^(-2*Δ)*r^(-2*Δ)/(r^α*r^α) := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_sub hr]
    ring_nf
  rw [he,Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) hr.le,
    Real.mul_rpow zero_le_two hr.le,Real.div_rpow ha hr.le]
  have hu : 0 < (2:ℝ)^(-2*Δ) := by positivity
  have hv : 0 < r^α := by positivity
  field_simp
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad
end
