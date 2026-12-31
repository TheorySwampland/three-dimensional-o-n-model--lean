module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Region
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Region
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Packing
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Nearest-neighbor separation of two prediction walls. An insertion
of smaller order than the lattice radius still fits after translation
by at most half the wall radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid

open PhaseDiagram Direction Filter
open Decay.Tensor (point corner)
open QuantumFieldTheory.SpinField.Critical (mem_box_norm)
open QuantumFieldTheory.SpinField.Critical.Activation (neighborhood_box)
open XY.Current.Packing (neighborhood_move_subset)
open scoped Topology

variable {J R : ℕ} {x y : Point}

theorem near (hJ : 1 ≤ J) (hR : J ≤ R) {v : Site}
    (hv : v ∈ neighborhood (interior R J y)) : dist (point R v) y ≤ 4 / (J:ℝ) := by
  have hj : 1 ≤ R / J := (Nat.le_div_iff_mul_le hJ).mpr (by simpa using hR)
  have he := neighborhood_box (R / J - 1)
  rw [Nat.sub_add_cancel hj] at he
  have hu := neighborhood_move_subset _ _ hv
  have hw : v - corner R y ∈ box (R/J) :=
    he ((mem_move (corner R y) _).mp (by simpa only [add_sub_cancel] using hu))
  simpa only [sub_add_cancel] using radius hJ hR le_rfl y ⟨_,hw⟩

theorem disjoint_neighborhood (hJ : 1 ≤ J) (hR : J ≤ R)
    (hx : 8 / (J : ℝ) < dist y x) :
    Disjoint (neighborhood (interior R J y)) (neighborhood (interior R J x)) := by
  refine Finset.disjoint_left.mpr fun v hv hw => ?_
  have h := (dist_triangle y (point R v) x).trans
    (add_le_add ((dist_comm _ _).trans_le (near hJ hR hv)) (near hJ hR hw))
  exact hx.not_ge (h.trans_eq (by ring))

theorem disjoint (hJ : 1 ≤ J) (hR : J ≤ R) (hx : 8 / (J : ℝ) < dist y x) :
    Disjoint (neighborhood (interior R J y)) (interior R J x) :=
  (disjoint_neighborhood hJ hR hx).mono_right (subset_neighborhood _)

theorem shifted_inside {t : Site} {d : ℕ}
    (h : ‖t‖ + (d:ℝ) + 1 ≤ ((R/J : ℕ):ℝ)) (y : Point) :
    move (corner R y + t) (box d) ⊆ interior R J y := by
  intro v hv
  obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hv
  change corner R y + t + u ∈ move (corner R y) (box (R/J - 1))
  rw [add_assoc, mem_move, mem_box_norm]
  refine (norm_add_le _ _).trans ((add_le_add le_rfl (mem_box_norm.mp hu)).trans ?_)
  have hd : ((R/J : ℕ):ℝ) ≤ ((R/J-1 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show R/J ≤ R/J-1+1 by omega)
  linarith only [h,hd]

theorem eventually_inside {t : ℕ → Site} {d R : ℕ → ℕ} (hJ : 1 ≤ J)
    (hR : Tendsto R atTop atTop)
    (hd : Tendsto (fun i => (d i : ℝ) / R i) atTop (𝓝 0))
    (ht : ∀ᶠ i in atTop, ‖t i‖ ≤ (R i : ℝ) / (2*J)) (y : Point) :
    ∀ᶠ i in atTop, move (corner (R i) y + t i) (box (d i)) ⊆ interior (R i) J y := by
  have hj : 0 < (J:ℝ) := Nat.cast_pos.mpr hJ
  filter_upwards [hR.eventually_ge_atTop (8*J),
    hd.eventually_le_const (by positivity : 0 < 1/(4*(J:ℝ))), ht]
    with i hi hd' ht'
  have hr : 0 < (R i:ℝ) := Nat.cast_pos.mpr (by omega)
  have h₁ : 8 ≤ (R i:ℝ)/J := (le_div_iff₀ hj).mpr (by exact_mod_cast hi)
  have h₂ : (d i:ℝ) ≤ (R i:ℝ)/J/4 := by
    exact ((div_le_iff₀ hr).mp hd').trans_eq (by field_simp)
  have h₃ : ‖t i‖ ≤ (R i:ℝ)/J/2 := ht'.trans_eq (by field_simp)
  have h₄ : (R i:ℝ)/J ≤ ((R i/J : ℕ):ℝ) + 1 := by
    rw [div_le_iff₀ hj]
    have h := Nat.mod_add_div (R i) J
    have hm := Nat.mod_lt (R i) hJ
    exact_mod_cast (show R i ≤ (R i / J + 1) * J by rw [mul_comm, mul_add, mul_one]; omega)
  exact shifted_inside (by linarith only [h₁,h₂,h₃,h₄]) y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Grid
end
