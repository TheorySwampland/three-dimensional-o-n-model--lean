module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Centering and the internal half-turn remove every energy below
one. A nonzero leading vector therefore has at least linear decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical Reference Meet.Reading Filter Finset
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Low
open Letter.Packet.Field.Plane (partialSum partial_local)
open Annulus.Symmetry (fixed fixedEigen fixedEigen_finite mem_eigen)
open Stress.Insertion.Radial (Lowest UnitRadius flow flow_symm band_mono)
open Stress (magneticExtension)
open Equator.Rigid (normalizedKernel)
open LocalTest (regular)
open NonGaussian (betaChi)
open scoped RealInnerProductSpace Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z w : space Q Δ}

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

theorem Leading.one_le (h : Leading v x d z) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (he : Outer v)
    (hz : z ≠ 0) : 1 ≤ d := by
  by_contra! hd
  obtain ⟨a⟩ := he.observe h.low h.mode
  suffices hn : ∀ n, a.read (piece x n) = 0 by
    have hr := a.controlled.read_sum x
    simp only [hn] at hr
    have h₀ := hr.unique hasSum_zero
    rw [h.read h.mode a,real_inner_self_eq_norm_sq] at h₀
    exact hz (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h₀))
  intro n
  obtain ⟨y,hy⟩ := v.U.slice_mem v.estimates n ⟨x,h.symmetric⟩
  have hy' : v.U.I v.fixed y = piece x n := Subtype.ext hy
  obtain ⟨f,hf⟩ := v.representative _ (piece_local x n)
  let X := (v.cylinder f).read v.system
  suffices hX : ⟪X,z⟫ = 0 by
    rw [a.local_read hf]
    exact mul_eq_zero_of_right _ hX
  have hc : Meet.Restart.Layer.average v.fixed (piece x n) = 0 := by
    rw [← hy']
    exact v.U.centered v.fixed y
  have hi : v.U.onTest v.fixed Annulus.Symmetry.halfTurn (piece x n) = piece x n := by
    rw [← hy']
    exact v.U.invariant v.fixed _ y
  let C := ‖(piece x n).val‖ * ‖z‖
  have hb (k : ℕ) : |⟪X,z⟫| ≤ C * ((k:ℝ)+1)^(-(1-d)) := by
    let t : ℝ := ((k:ℝ)+1)⁻¹
    have ht : UnitRadius t := ⟨by positivity,
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg k))⟩
    have h₁ := Field.Plane.even v hν hS hp hQ (piece x n) f hf hc hi ht
    have h₂ := flow_symm v.system.geometry.conformal v.system.geometry.bounded ht X z
    rw [(mem_eigen.mp h.mode.1) _ ht,real_inner_smul_right] at h₂
    have h₃ := (abs_real_inner_le_norm _ z).trans
      (mul_le_mul_of_nonneg_right h₁ (norm_nonneg z))
    change |⟪flow (magneticExtension (normalizedKernel Q)) Δ t X,z⟫| ≤ _ at h₃
    rw [h₂,abs_mul,abs_of_pos (Real.rpow_pos_of_pos ht.1 d)] at h₃
    have h₄ : ((k:ℝ)+1)^(-(1-d)) = t^(1-d) := by
      rw [Real.rpow_neg (by positivity),← Real.inv_rpow (by positivity)]
    rw [h₄,Real.rpow_sub ht.1,Real.rpow_one,mul_div_assoc',
      le_div_iff₀ (Real.rpow_pos_of_pos ht.1 d)]
    refine le_trans (le_of_eq (mul_comm _ _)) (h₃.trans_eq ?_)
    unfold C
    ring
  have hl := ((tendsto_rpow_neg_atTop (sub_pos.mpr hd)).comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul C
  rw [mul_zero] at hl
  exact abs_eq_zero.mp (le_antisymm (ge_of_tendsto' hl hb) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
