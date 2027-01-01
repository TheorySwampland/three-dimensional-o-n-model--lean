module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Inverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Lifting.Finite
import Mathlib.Tactic.Positivity

/-! A bounded inverse on the finite table family provides an
admissible seed of common support and bounded sup norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (FixedOn fixed_expand)
open Carrier.Spin (carryWord)
open Spectrum (Base Admitted)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q} {V : Hilbert q}

open scoped Ring
open Carrier.Contact (Words Follows)
open Joining.Lifting (Frame)
open Speed.Depth.Radial.Magnetic.Actual.Pin (regular)

namespace Panel

variable [FiniteDimensional ℝ F] (w : Panel β F N) (x : Base β L q)
    (M : Hilbert q →ₗ[ℝ] F) {H : ℝ} (D : F ≃ₗ[ℝ] F)

theorem frame_support (z : F) : FixedOn x.strict N ((w.frame x M D).seed z) :=
  w.fixedOn x (w.back x M z)

theorem frame_admitted (z : F) : Admitted x ((w.frame x M D).seed z) :=
  w.admitted x (w.back x M z)

def price (H : ℝ) := 1 + 2 * (‖w.value.toContinuousLinearMap‖ * H)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem price_pos (hH : 0 ≤ H) : 0 < w.price H := by
  unfold price
  positivity

theorem supported (hr : w.Right x M H) :
    (w.frame x M D).Supported N (w.price H) := by
  intro z hz
  let u := w.back x M z
  let g := w.value u
  have hu : ‖u‖ ≤ H := by simpa only [hz,mul_one] using (w.back x M).le_of_opNorm_le hr.bound z
  have hg : ‖g‖ ≤ ‖w.value.toContinuousLinearMap‖ * H :=
    (w.value.toContinuousLinearMap.le_opNorm u).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
  have hf (y : Word A N) : |g y| ≤ ‖w.value.toContinuousLinearMap‖ * H :=
    (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm g y).trans hg)
  have hm := (Meet.Taylor.table q x.strict (box N)).abs_mean_bound hf
  rw [frame_apply,seed_eq,Passage.centered]
  refine ⟨_,rfl,fun y => ?_⟩
  rw [← sub_eq_add_neg]
  refine (abs_sub _ _).trans ((add_le_add (hf y) hm).trans ?_)
  rw [← two_mul]
  exact le_add_of_nonneg_left zero_le_one

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
