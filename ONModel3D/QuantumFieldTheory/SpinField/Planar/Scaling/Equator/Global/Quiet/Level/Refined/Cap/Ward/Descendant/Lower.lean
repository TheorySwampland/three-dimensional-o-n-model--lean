module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Grade
import Mathlib.Tactic.FunProp

/-! Lowering the exact energy projection against a compressed
translation detects every nonprimary contribution at that energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant

open Critical Filter
open Stress.Insertion.Radial
open Stress.Multiple.Expansion (modes)
open Thermal.Infrared.Energy (tendsto_flow cut_mem)
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ p d r : ℝ} (s : System Q Δ)
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Space K₁ Δ
variable {x y z : Space (Stress.magneticExtension (normalizedKernel Q)) Δ}
open Selection.Letter.Packet.Field.Annulus.Symmetry (eigen mem_eigen eigen_finite)
open Thermal.Infrared.Energy (commute_projection)
open Thermal.Reheat.Axis.Scalar.Curl (raised_eigen)

include s in
theorem pair {i : Fin 3} (hy : Lowers i x y) (hr : Regular r) (u : E) :
    ⟪x,raised K₁ Δ hr.radius i u⟫ = ⟪y,flow K₁ Δ r u⟫ := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  refine (dense_lift K₁ Δ).induction_on
    (p := fun v => ⟪x,raised K₁ Δ hr.radius i v⟫ = ⟪y,flow K₁ Δ r v⟫) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  rw [raised_lift hc hb (transverse_bound hc hb) hr,flow_lift hc hb hr.radius,
    ← lift_shrink K₁ Δ hr.radius,hy]

include s in
theorem lowest (hr : Regular r) (hx : Eigen K₁ Δ d x)
    (h : ∀ i : Fin 3, ∀ y : E, Eigen K₁ Δ (d-1) y → ⟪x,raised K₁ Δ hr.radius i y⟫ = 0) :
    Lowest x := by
  intro i f
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨y,_,hy⟩ := band_lowers hc hb hx.band i
  have he := hy.eigen hc hb hx
  have hh := h i y he
  rw [pair s hy hr,he _ hr.radius,real_inner_smul_right] at hh
  have h₀ := inner_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left
    (Real.rpow_pos_of_pos hr.radius.1 _).ne')
  rw [← hy f,h₀,inner_zero_left]

def part (d : ℝ) (x : E) : E :=
  let _ := eigen_finite s d
  (eigen Q Δ d).starProjection x

theorem part_eigen (d : ℝ) (x : E) : Eigen K₁ Δ d (part s d x) := by
  let _ := eigen_finite s d
  exact mem_eigen.mp ((eigen Q Δ d).starProjection_apply_mem x)

theorem part_read (hy : Eigen K₁ Δ d y) : ⟪part s d x,y⟫ = ⟪x,y⟫ := by
  let _ := eigen_finite s d
  have h := (eigen Q Δ d).starProjection_inner_eq_zero x _ (mem_eigen.mpr hy)
  rw [inner_sub_left] at h
  exact (sub_eq_zero.mp h).symm

theorem part_lowest (hr : Regular r) (hd : d-1 ≤ p)
    (h : ∀ i : Fin 3, ∀ y ∈ Band K₁ Δ p, ⟪x,raised K₁ Δ hr.radius i y⟫ = 0) :
    Lowest (part s d x) := by
  refine lowest s hr (part_eigen s d x) ?_
  intro i y hy
  have he := raised_eigen s.geometry.conformal s.geometry.bounded hr hy i
  rw [sub_add_cancel] at he
  rw [part_read s he]
  exact h i y (band_mono hd hy.band)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Descendant
end
