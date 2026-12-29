module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Global
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Deletion

/-! The spatial tail of the actual reverse matrix survives after
multiplying every prediction step by the block volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Letter.Packet
open LocalTest (regular reverse)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (e : Estimates hk)

def scaledReverse : Module.End ℝ (regular hk) := (width m:ℝ)^3 • reverse e

theorem reverse_power_val (t : ℕ) (x : regular hk) :
    (((reverse e)^t) x).val = ((step hk)^t) x.val := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,← ih]
    rfl

theorem scaledReverse_power_val (t : ℕ) (x : regular hk) :
    (((scaledReverse e)^t) x).val = ((width m:ℝ)^3)^t • (((reverse e)^t) x).val := by
  rw [scaledReverse,smul_pow,LinearMap.smul_apply,Submodule.coe_smul_of_tower]

theorem scaledReverse_extends : Extends (scaledReverse e) :=
  ⟨(width m:ℝ)^3 • step hk,fun _ => rfl⟩

theorem scaledReverse_spatialTail : SpatialTail (scaledReverse e) := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos m)
  refine ⟨e.H,e.s^2,(width m:ℝ)^3,e.C,pow_pos e.space_pos 2,
    pow_lt_one₀ e.space_pos.le e.space_lt (by decide),pow_nonneg hw.le 3,e.nonneg,?_⟩
  intro t n x hx j hj
  let f := fun y => (source hk).average (cubes.box n) y x.val
  have hf : (Hilbert.tests q).expand (cubes.box n) f = x.val :=
    ((source hk).localize_apply _ _).symm.trans hx
  have h := e.space t n f j hj
  dsimp only at h
  rw [hf] at h
  rw [scaledReverse_power_val,reverse_power_val,map_smul,norm_smul_of_nonneg (pow_nonneg (pow_nonneg hw.le 3) t)]
  exact (mul_le_mul_of_nonneg_left h (pow_nonneg (pow_nonneg hw.le 3) t)).trans_eq (by simp only [mul_assoc])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
