module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Mixed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial envelopes for all normalized coordinates on a
curvature band. The envelope may grow with the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (Window)
open Source.Gate (width width_pos scale)
open Final.Moment (Range MixedPrice MixedEstimate)
open scoped ContDiff Topology BoundedContinuousFunction

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {O : Set (FieldLaw 2)}
    {C K ε κ N ξ B : ℝ} {m : ℕ}

open Source.Motion
open Final.Moment (depth)
namespace Tile

variable {P : Tile}

structure Band (P : Tile) (K : ℝ) : Prop where
  unit : 1 ≤ K
  time : P.t ∈ Icc (0:ℝ) 1
  curve : P.s ∈ Icc K⁻¹ K
  center : ‖P.center‖ ≤ K

namespace Band

variable (h : Band P K)
include h

theorem positive : 0 < K := zero_lt_one.trans_le h.unit

theorem curve_pos : 0 < P.s := (inv_pos.mpr h.positive).trans_le h.curve.1

theorem sqrt_le : √P.s ≤ K :=
  (Real.sqrt_le_iff.mpr ⟨h.positive.le,h.curve.2.trans
    (by simpa only [sq] using le_mul_of_one_le_right h.positive.le h.unit)⟩)

theorem sqrt_inv : (√P.s)⁻¹ ≤ K := by
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_iff.mpr ⟨h.positive.le,((inv_le_comm₀ h.curve_pos h.positive).mpr
    h.curve.1).trans (by simpa only [sq] using le_mul_of_one_le_right h.positive.le h.unit)⟩

theorem width_bounds : Source.Gate.width P.s ∈ Icc K⁻¹ 1 :=
  ⟨le_min (inv_le_one_of_one_le₀ h.unit)
    ((inv_le_inv₀ h.positive (sqrt_pos.mpr h.curve_pos)).mpr h.sqrt_le),min_le_left ..⟩

theorem width_inv : (Source.Gate.width P.s)⁻¹ ≤ K :=
  (inv_le_comm₀ (width_pos h.curve_pos) h.positive).mpr h.width_bounds.1

theorem span_le : Profile.span P.s ≤ K^2 := by
  rw [Profile.span,mul_inv,sq]
  exact mul_le_mul h.width_inv h.sqrt_inv (by positivity) h.positive.le

theorem d_le : D P.s P.center ≤ 1 + K^3 := by
  apply add_le_add_right
  have hp := (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) h.center 2)
  exact (mul_le_mul h.curve.2 hp (Source.quadratic_nonneg _) h.positive.le).trans_eq
    (by ring)

theorem scale_upper : Source.Gate.scale P.t P.s P.u P.center ≤ exp 1 * (1+K^3) := by
  have hp := h.curve_pos
  have hu : U P.s P.center P.u ≤ 1+K^3 :=
    (div_le_self (D_pos hp.le _).le (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg _) (Q_nonneg hp.le _)))).trans h.d_le
  exact mul_le_mul ((mul_le_of_le_one_right (exp_pos _).le h.width_bounds.2).trans
    (exp_le_exp.mpr h.time.2)) hu (U_pos hp.le _ _).le (exp_pos _).le

theorem source_depth (e : Patch P B) : depth P.originAt ≤ 1+K^2 := by
  unfold depth originAt Source.Gate.origin
  rw [norm_smul,Real.norm_eq_abs,abs_neg,
    abs_of_nonneg (div_nonneg e.time.1 (width_pos e.curve).le),div_eq_mul_inv,sq]
  exact add_le_add_right (mul_le_mul
    ((mul_le_of_le_one_left (inv_pos.mpr (width_pos e.curve)).le e.time.2).trans h.width_inv)
    h.center (norm_nonneg _) h.positive.le) _

end Band
end Tile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
