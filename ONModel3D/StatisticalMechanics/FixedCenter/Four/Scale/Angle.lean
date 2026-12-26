module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale.Factor

/-! The angular product has one independent factor in each layer.
All second-layer data remain fixed in the entropy test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale

open MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side Vertex Pos)

variable {N : ℕ+} {V E : Type} [Fintype E] (G : Graph N V E)
  {s : ℝ} {T : Side E → ℝ}

def angle (s : ℝ) (q : Background N V E) (b : Bool) (T : Side E → ℝ)
    (θ : Vertex V E → Circle) :=
  XY.angleWeight (Shift.charge G.u G.v) (Leaf.strength (amp G q b) s T) 1 θ

theorem angle_split (s : ℝ) (q : Background N V E) (U T : Side E → ℝ)
    (ψ θ : Vertex V E → Circle) :
    XY.angleWeight (Word.graph G) (Word.rates G s (fill q U T)) 1 (joinLeft ψ θ) =
      angle G s q false U ψ * angle G s q true T θ := by
  rw [XY.angleWeight, Fintype.sum_prod_type, Fintype.sum_bool, add_comm, Real.exp_add]
  rfl

variable [Fintype V]

def constant (s : ℝ) (q : Background N V E) (U : Side E → ℝ) (ψ : Vertex V E → Circle) :=
  outer G s q U * angle G s q false U ψ

theorem constant_pos (hs : 0 < s) (q : Background N V E) (U : Side E → ℝ)
    (ψ : Vertex V E → Circle) : 0 < constant G s q U ψ :=
  mul_pos (outer_pos G hs q U) (Real.exp_pos _)

theorem joint_pos (hs : 0 < s) (p : Profile N V E) (θ : Table V E → Circle) :
    0 < View.joint G s p θ :=
  mul_pos (mul_pos (prefactor_pos G hs) (Real.exp_pos _)) (Real.exp_pos _)

theorem area_joint (hs : 0 < s) (q : Background N V E) (U : Side E → ℝ)
    (ht : Pos T) (ψ θ : Vertex V E → Circle) :
    area T * View.joint G s (fill q U T) (joinLeft ψ θ) =
      constant G s q U ψ * Shift.base G.u G.v (amp G q true) s T θ := by
  rw [View.joint, ← mul_assoc, area_rho G hs q U ht, angle_split, constant,
    mul_mul_mul_comm, Shift.base]
  rfl

theorem factor (hs : 0 < s) (q : Background N V E) (U : Side E → ℝ)
    (ht : Pos T) (ψ θ : Vertex V E → Circle) :
    ENNReal.ofReal (area T) * ENNReal.ofReal (View.joint G s (fill q U T) (joinLeft ψ θ)) =
      ENNReal.ofReal (constant G s q U ψ) *
        ENNReal.ofReal (Shift.base G.u G.v (amp G q true) s T θ) := by
  rw [← ENNReal.ofReal_mul (area_pos ht).le, area_joint G hs q U ht,
    ENNReal.ofReal_mul (constant_pos G hs q U ψ).le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Scale
end
