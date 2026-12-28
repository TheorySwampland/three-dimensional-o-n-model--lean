module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Integer

/-! At any allowed continuum radius a single patch count suffices for
all large lattice radii. The number is independent of the accuracy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier

open StatisticalMechanics Critical Critical.Interaction Filter
open Recovery (location)
open Recovery.Block
open Stress.Fixed.Construction.Mesh.Root.Block (index_mem)

variable {r : ℝ} {n k L : ℕ}

theorem cover (hn : 0 < n) (hl : 1/8 < r) (hr : r < 1/4)
    (hk : 1 ≤ k) (hc : 6*(k:ℝ) ≤ clearance r * n) (hL : n ≤ L*k) :
    ∃ T : Finset Site, T.card ≤ Cover.count 1 L ∧ Cover.bounded T k ∧
      (∃ D : Finset Site, Screen.Separates T k (outer n) (inner n) D) ∧
      (Screen.region T (2*k) : Set Site) ⊆ location (reciprocal n hn) ⁻¹' zone r := by
  let D := ball (middle r * n)
  let T := Cover.grid 0 k (wall D)
  have hs (y : Site) (hy : y ∈ Screen.region T (2*k)) :
      location (reciprocal n hn) y ∈ zone r ∧ y ∉ inner n := by
    obtain ⟨c,hc',he⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc'
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    exact zone_patch hn hl hr hk hc hx (Cover.add (Cover.reverse (index_mem 0 k x)) he (by omega))
  have h₁ : inner n ⊆ D := by
    apply ball_mono
    unfold middle
    linarith only [mul_lt_mul_of_pos_right hl (Nat.cast_pos.mpr hn)]
  have h₂ : D ⊆ ball (width 1 n) := by
    apply ball_mono
    unfold middle width
    linarith only [mul_lt_mul_of_pos_right hr (Nat.cast_pos.mpr hn)]
  exact ⟨T, Cover.grid_card (middle_bound hr hn) hL, Cover.grid_bounded 0 k (wall D),
    ⟨D, Cover.grid_cover 0 k (wall D), Finset.disjoint_left.mpr fun y hy => (hs y hy).2,
      Or.inr ⟨h₁, Finset.sdiff_disjoint.symm.mono_left h₂⟩⟩, fun y hy => (hs y hy).1⟩

theorem scales (hr : r < 1/4) :
    ∃ q : ℕ, 1 ≤ q ∧ Tendsto (fun n : ℕ => n/q) atTop atTop ∧
      ∀ n : ℕ, 1 ≤ n/q → n ≤ 2*q*(n/q) ∧ 6*↑(n/q) ≤ clearance r * (n:ℝ) := by
  have h : 0 < clearance r := div_pos (sub_pos.mpr hr) (by norm_num)
  obtain ⟨q,hq,hd⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop h).eventually_ge_atTop 6)).exists
  refine ⟨q, hq, ?_, fun n hn => ⟨Recovery.Block.Unit.cover hq hn, ?_⟩⟩
  · refine tendsto_atTop.2 fun m => ?_
    exact (eventually_ge_atTop (m*q)).mono fun _ hm => (Nat.le_div_iff_mul_le hq).mpr hm
  refine (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc, mul_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.div_mul_le_self n q) h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier
end
