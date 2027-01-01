module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Joint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each face of the mixed measurement contributes the sign of its unmarked exterior legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity

open Network Network.Flow
open Mark (negative)
open Mark.Orbit (polarity)
open Mixed (Graph)
open Letter.Period.Magnetic (N)
open scoped Classical

open Critical (Spacing)
open Registration
open Registration.Arm (Anchor)

variable {κ I : Type} {F : Frame κ} {M : Model F}
    {K τ H r : ℝ} {u : I → Atlas.Space} {x : I} {t ρ : Spacing}

open Patch

variable {L : Patch.Local M u x r H}
    (h : Ready M K t) (hk : K = 4*M.radius) (a : UnitAt F K r ρ)
    (z : Anchor (u x))
    (hh : ∀ g, M.Valid u (32*r) {x} g → polarity negative g.word * L.read g = L.read g)

include hh

theorem joint_read (j : Fin F.ends.count) (y : M.Label u r {x})
    (hv : M.Valid u (32*r) {x} (joint ρ t z j y)) :
    polarity negative y.val.word * L.read (joint ρ t z j y) =
      (-1:ℝ)^(F.ends.outer j).size * L.read (joint ρ t z j y) := by
  have h₀ := hh _ hv
  rw [joint_sign] at h₀
  have hs (m : ℕ) : (-1:ℝ)^m * (-1:ℝ)^m = 1 := by rw [← mul_pow]; norm_num
  conv_rhs => rw [← h₀,← mul_assoc,mul_left_comm _ (polarity _ _),hs,mul_one]

theorem test_read (j : Fin F.ends.count) (y : M.support u r {x}) :
    read h hk a z j L (restricted M u r x y) =
      (-1:ℝ)^(F.ends.outer j).size * read h hk a z j L y := by
  change N.eval _ (restricted M u r x y) (table h hk a z j L) =
    _ * N.eval _ y (table h hk a z j L)
  rw [restricted,N.eval_push,← smul_eq_mul,← map_smul]
  refine congrArg (N.eval _ y) (Table.ext fun g => ?_)
  change polarity negative g.val.word * test z j L t ρ g =
    (-1:ℝ)^(F.ends.outer j).size * test z j L t ρ g
  rw [test,← mul_div_assoc,← mul_div_assoc,joint_read z hh j g (joint_valid h hk a z j g)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity
end
