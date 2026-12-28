module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Predict.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the relative width before the mesh. The initial radius
has the parity required by the strip estimate and the full panel
leaves four extra lattice steps at the faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer

open Critical NonGaussian Filter StatisticalMechanics Scaling.Equator.Window
open Stress.Fixed.Construction.Displacement.Report.White.Predict (offset choose_offset)

theorem choose_width (m : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, ∃ r k : ℕ,
      0 < r ∧ 1 ≤ k ∧ 8*k ≤ r ∧ m*k ≤ r/8 ∧ 2*r+k-1 = n ∧
      ⌊(1+δ) * (↑(2*r) : ℝ)⌋₊ + 4 ≤ n := by
  obtain ⟨δ,hδ,h₁,h⟩ := choose_offset (C := 128*((m:ℝ)+1)) (by positivity) zero_lt_one
  have ht : Tendsto (fun n : ℕ => δ * (↑(2*n) : ℝ)) atTop atTop := by
    refine (tendsto_natCast_atTop_atTop.comp ?_).const_mul_atTop hδ
    exact tendsto_atTop_mono (f := id) (fun n => show n ≤ 2*n by omega) tendsto_id
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [h, eventually_gt_atTop 0,
    (tendsto_nat_floor_atTop.comp ht).eventually_ge_atTop 4] with n hn hn' hs
  let t := offset δ n
  have ht' : 4 ≤ t := hs.trans (Nat.le_succ _)
  have hc : 128*(m+1)*t ≤ n := by
    have hf := (div_le_iff₀ (Nat.cast_pos.mpr hn' : (0:ℝ) < n)).mp hn.2
    rw [one_mul] at hf
    exact_mod_cast hf
  have hl : 128*(m*t) + 128*t ≤ n := by
    rw [show 128*(m*t) + 128*t = 128*(m+1)*t by ring]
    exact hc
  let r := n/2 - t
  let k := n+1 - 2*r
  have hu : 2*r + 2*t ≤ n := by unfold r; omega
  have hv : 1 ≤ k ∧ k ≤ 4*t := by unfold k r; omega
  have hm : m*k ≤ 4*(m*t) := (Nat.mul_le_mul_left m hv.2).trans_eq (by ring)
  have hr : 0 < r ∧ 8*k ≤ r ∧ m*k ≤ r/8 ∧ 2*r+k-1 = n := by
    unfold k r at *
    omega
  refine ⟨r,k,hr.1,hv.1,hr.2.1,hr.2.2.1,hr.2.2.2,?_⟩
  have he : ⌊δ * (↑(2*r) : ℝ)⌋₊ ≤ t := by
    refine (Nat.floor_mono (mul_le_mul_of_nonneg_left ?_ hδ.le)).trans (Nat.le_succ _)
    exact Nat.cast_le.mpr (by omega)
  rw [add_mul, one_mul, add_comm (↑(2*r) : ℝ), Nat.floor_add_natCast (by positivity)]
  omega

variable {δ : ℝ} {r : ℕ} {B : Finset Site} {c : Site}

def gap (hδ : 0 < δ) (hu : δ ≤ 1) (hb : Disjoint B (move c (box (4*r)))) :
    Ramp.Gap c (2*r) ∅ where
  a := 1
  b := 1 + δ
  one := le_rfl
  lt := lt_add_of_pos_right _ hδ
  two := by linarith only [hu]
  P := move c (box (2*r-1))
  Q := B
  inside := by
    simp only [Ramp.ball,one_mul,Nat.floor_natCast]
    exact Finset.map_subset_map.mpr (Cut.box_subset (by omega))
  outside := by
    have h : Ramp.ball c (2*r) 2 = move c (box (4*r)) := by
      rw [Ramp.ball, show (2:ℝ) * (↑(2*r):ℝ) = ↑(4*r) by push_cast; ring, Nat.floor_natCast]
    exact hb.mono_right ((Ramp.ball_mono (show 1+δ ≤ 2 by linarith only [hu])).trans h.subset)
  left_free := Finset.disjoint_empty_right _
  right_free := Finset.disjoint_empty_right _

theorem gap_width (hδ : 0 < δ) (hu : δ ≤ 1)
    (hb : Disjoint B (move c (box (4*r)))) : (gap hδ hu hb).width = δ := by
  change (1:ℝ) + δ - 1 = δ
  ring

theorem gap_support (hδ : 0 < δ) (hu : δ ≤ 1) (hb : Disjoint B (move c (box (4*r)))) :
    (gap hδ hu hb).band ⊆ move c (box ⌊(1+δ) * (↑(2*r) : ℝ)⌋₊) :=
  Finset.sdiff_subset

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer
end
