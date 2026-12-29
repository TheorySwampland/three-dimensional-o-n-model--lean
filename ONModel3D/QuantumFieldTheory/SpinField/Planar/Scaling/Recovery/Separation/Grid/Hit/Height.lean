module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Grid.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mesh
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius
import Mathlib.Tactic.Linarith

/-! Before the first visit near a separator, an ordinary word must
reach every intermediate distance level to within a lattice step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid

open Critical QFTInfra.Foundation Metric
open NonGaussian.Bridge (ordinary ordinary_last_step freeGraph)
open NonGaussian.Threshold (betaChi_pos)

variable {Λ : Finset Site} {x y : ↥Λ} {w : List ↥Λ} {b : Spacing}

theorem norm_bound {M : ℕ} {p : Site} (hb : b.val ≤ 1)
    (hp : p ∈ box (M * meshRadius b)) : ‖location b p‖ ≤ M := by
  have hh := mem_box_norm.mp hp
  rw [Nat.cast_mul] at hh
  calc
    ‖location b p‖ = b.val * ‖p‖ := norm_sample_site b p
    _ ≤ b.val * ((M:ℝ) * meshRadius b) := mul_le_mul_of_nonneg_left hh b.property.le
    _ = M * ((meshRadius b:ℝ) * b.val) := by rw [mul_comm, mul_assoc]
    _ ≤ M := mul_le_of_le_one_right (Nat.cast_nonneg _) (meshRadius_mul_le_one hb)

theorem height {u : ℝ} {K : Set (Point 2)} (hb : b.val ≤ u)
    (hx : u < infDist (location b x.val) K)
    (hw : ordinary (freeGraph betaChi_pos.le Λ) 1 x y w ≠ 0)
    (hh : ∃ z ∈ w, ∃ p ∈ K, dist (location b z.val) p ≤ b.val) :
    ∃ i ∈ w, |infDist (location b i.val) K - u| ≤ b.val := by
  obtain ⟨z,hz,p,hp,hz'⟩ := hh
  have hs : infDist (location b z.val) K ≤ u :=
    (infDist_le_dist_of_mem hp).trans (hz'.trans hb)
  obtain ⟨l,i,t,rfl,hi,hl,_⟩ := (NonGaussian.Height.first_of_forall
    (hit := fun v : ↥Λ => infDist (location b v.val) K ≤ u) (good := fun _ => True)
    hz hs (by simp)).split
  have hn : x ≠ i := by
    rintro rfl
    exact hx.not_ge hi
  obtain ⟨j,hj,he⟩ := ordinary_last_step hn hw
  have hg := infDist_le_infDist_add_dist (s := K)
    (x := location b j.val) (y := location b i.val)
  rw [Section.step b he] at hg
  have ht : u < infDist (location b j.val) K := not_le.mp (hl j hj)
  refine ⟨i,by simp,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [hg,ht]
  exact (sub_nonpos.mpr hi).trans b.property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Grid
