module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Inflate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Energy
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Both finite cylinders use one separated pair of balls. The
second cylinder is a truncation of the fixed potential. At the
first cylinder one may use either that same potential or a
centered finite test with one positive magnetic exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane

open Critical Reference Meet.Reading Filter
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter.Restart.Symmetry (Group3)
open Annulus.Symmetry (halfTurn)
open LocalTest (regular)
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} (v : Model Q Δ m A)

open Meet.Restart.Layer (shiftMap shiftMap_apply)
open Low (Setup)
open NonGaussian (betaChi)

def pair (x y : regular v.fixed) (i : Site) :=
  ⟪x.val,(shiftMap v.fixed v.homogeneous i y).val⟫

theorem rough (x y : regular v.fixed) (i : Site) :
    |pair v x y i| ≤ ‖x.val‖ * ‖y.val‖ := by
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [isometry])

private theorem triangle (x y : ℝ) : |x| ≤ |y| + |x-y| := by
  simpa only [add_sub_cancel] using abs_add_le y (x-y)

theorem right_tail (x y : regular v.fixed) (i : Site) (N k : ℕ) :
    |pair v x y i| ≤ |pair v x (partialSum v y N) i| +
      ‖x.val‖ * (price v y k / ((N:ℝ)+1)^k) := by
  have h := rough v x (y-partialSum v y N) i
  rw [Submodule.coe_sub] at h
  replace h := h.trans (mul_le_mul_of_nonneg_left (tail v y N k) (norm_nonneg _))
  apply le_trans _ (add_le_add le_rfl h)
  unfold pair
  rw [map_sub,Submodule.coe_sub,inner_sub_right]
  exact triangle _ _

theorem left_tail (x y : regular v.fixed) (i : Site) (N k : ℕ) :
    |pair v x y i| ≤ |pair v (partialSum v x N) y i| +
      (price v x k / ((N:ℝ)+1)^k) * ‖y.val‖ := by
  have h := rough v (x-partialSum v x N) y i
  rw [Submodule.coe_sub] at h
  replace h := h.trans (mul_le_mul_of_nonneg_right (tail v x N k) (norm_nonneg _))
  apply le_trans _ (add_le_add le_rfl h)
  unfold pair
  rw [Submodule.coe_sub,inner_sub_left]
  exact triangle _ _

def Energy (g : regular v.fixed) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ N : ℕ, ∃ f : (↥(box N) → A) → ℝ,
    (partialSum v g N).val = (Hilbert.tests v.q).expand (box N) f ∧
    ‖(v.cylinder f).read v.system‖ ≤ C / ((N:ℝ)+1)^3

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {r : ℕ}

theorem radial_energy (s : Setup v r) (u : Fin r → ℝ)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v) :
    ∃ C, Energy v (s.potential u) C := by
  obtain ⟨C,hC,h⟩ := s.energy u hν hS hp hQ he
  refine ⟨C,hC,fun N => ?_⟩
  obtain ⟨f,hf⟩ := v.representative _ (partial_local v (s.potential u) N)
  refine ⟨f,hf,h N f ?_⟩
  rwa [partialSum,Submodule.coe_sum] at hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane
end
