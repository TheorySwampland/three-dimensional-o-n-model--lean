module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Clock
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Displace a source by a pair of orthogonal spatial reflections.
For small parameters it remains exterior in its original chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ b : ℝ} {R : Spacing}
open Cayley (transform Far)
open Evolution (Source)
open scoped Classical Matrix

theorem radius_pos (ha : 1 < a) : 0 < sqrt (a^2-1) :=
  sqrt_pos.mpr (sub_pos.mpr (one_lt_pow₀ ha (by decide : (2:ℕ) ≠ 0)))

theorem radius_id (ha : 1 < a) : (sqrt (a^2-1))^2 = a^2-1 :=
  sq_sqrt (sub_nonneg.mpr (one_le_pow₀ ha.le))

def reflectSource (d : Scalar.Law Q c Δ) (i : Fin 3) (ha : 1 < a) (f : Test Q c) :=
  f.circle d (mark i a) (radius_pos ha)

def pair (d : Scalar.Law Q c Δ) (i : Fin 3) (ht : Short t) (f : Test Q c) :=
  reflectSource d i (pivot_pos ht.1 ht.2.1) (reflectSource d i (by norm_num : (1:ℝ) < 2) f)

theorem paired (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (ht : Short t) (f : Test Q c) :
    Maps Δ f (pair d i ht f) (cell i 1 t) := by
  have h₂ : (1:ℝ) < 2 := by norm_num
  have hp := pivot_pos ht.1 ht.2.1
  exact ((marked d hi (radius_pos h₂) (radius_id h₂) f).then_move
    (marked d hi (radius_pos hp) (radius_id hp) _)).replace (double ht.1 ht.2.2 i)

def shift (d : Scalar.Law Q c Δ) (i : Fin 3) (R : Spacing) (f : Test Q c) (t : ℝ) :=
  if ht : Short t then
    (pair d i ht (initial d R f)).resize d.scales R.property
  else f

theorem shift_maps (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (R : Spacing) (f : Test Q c)
    (ht : Short t) :
    Maps Δ f (shift d i R f t) (normalized i 1 R.val t) := by
  rw [shift,dite_eq_left ht]
  exact ((scaled d (one_div_pos.mpr R.property) f).then_move
    (paired d hi ht _)).then_move (scaled d R.property _)

theorem shift_far (d : Scalar.Law Q c Δ) (hi : i ≠ 0) (R : Spacing) (f : Source Q c) :
    ∀ᶠ t in 𝓝 (0:ℝ), Far (shift d i R f.val t) :=
  valid 1 R.property i f.property (short.mono fun _ ht => shift_maps d hi R f.val ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
