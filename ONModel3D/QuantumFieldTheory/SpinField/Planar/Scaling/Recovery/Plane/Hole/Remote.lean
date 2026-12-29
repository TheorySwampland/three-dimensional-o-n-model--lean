module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Island.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Slit.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Sparse.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Square.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A sufficiently large retained layer screens a fixed finite hole
from the distant part of the plane. The actual angular information
bound is transferred to the finite digit records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Remote

open Filter Finset MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator Scaling.Equator.Arm.Opening
open Scaling.Equator.Plane (layer place sample data block)
open Scaling.Equator.Prior (flat)
open Scaling.Equator.Prior.Square (shannon)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

private theorem angle (hν : IsFreeBoundaryState betaChi ν)
    (Y : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, Y ⊆ layer m ∧ ∀ᶠ n in atTop, layer m ⊆ layer n ∧
      Prior.cmi (sample n) (flat (layer m \ Y)) (flat Y) (flat (layer n \ layer m)) ≤ ε := by
  obtain ⟨w, hw, _, h⟩ := Guard.classical hν (Guard.slit hν (Guard.dense hν))
    (s := 1) one_pos hε
  let ω : Circle × ℂ := (1,0)
  have hω : ω.2 ∈ Sweep.cell := by
    rw [Sweep.mem_cell]
    norm_num [ω, Set.mem_Ico]
  let B := ∑ j ∈ Y, ‖Sweep.position ω j‖
  have hB (j : Sweep.Site) (hj : j ∈ Y) : ‖Sweep.position ω j‖ ≤ B :=
    single_le_sum (fun _ _ => norm_nonneg _) hj
  obtain ⟨r, hr, hrB, hrw⟩ := (h.and ((eventually_ge_atTop B).and
    ((tendsto_id.const_mul_atTop hw).eventually_ge_atTop B))).exists
  filter_upwards [Plane.Limit.eventually_layer Y, eventually_ge_atTop ⌈r + B + 2⌉₊] with m hY hm
  refine ⟨hY, ?_⟩
  let M := layer m \ Y
  have hu : M ∪ Y = layer m := sdiff_union_of_subset hY
  have hcol (j : Sweep.Site) (hj : j ∈ Y) : Sweep.position ω j ∈ Guard.Column w r :=
    ⟨(Complex.abs_re_le_norm _).trans ((hB j hj).trans hrw),
      (Complex.abs_im_le_norm _).trans (by linarith only [hB j hj,hrB,norm_nonneg (Sweep.position ω j)])⟩
  have hnear (i j : Sweep.Site) (hj : j ∈ Y)
      (hij : ‖Sweep.position ω i - Sweep.position ω j‖ ≤ 1*r) : i ∈ layer m := by
    have hi : ‖Sweep.position ω i‖ ≤ r+B := by
      linarith only [norm_sub_norm_le (Sweep.position ω i) (Sweep.position ω j), hB j hj, hij]
    have hi' := Guard.bounded hω (x := place i) (K := r+B) rfl (by
      simpa only [Guard.spot_place] using hi)
    have hceil : r+B+2 ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    exact Guard.place_box.mp (Guard.mem_box.mpr (hi'.trans hceil))
  filter_upwards [hr ω hω, Plane.Limit.eventually_layer (layer m)] with n hn hmn
  refine ⟨hmn, ?_⟩
  have hM : M ⊆ layer n := sdiff_subset.trans hmn
  have hX : Y ⊆ layer n \ M := fun i hi =>
    mem_sdiff.mpr ⟨hmn (hY hi), fun hM' => (mem_sdiff.mp hM').2 hi⟩
  have h := hn M Y hM hX hcol (fun i _ j hj hij => by
    rw [hu]
    exact hnear i j hj hij)
  simpa only [hu] using h

/-- For every sufficiently large retained layer, the distant digit
record contributes arbitrarily small conditional information. The digit
order may be taken after the larger cube has been fixed. -/
theorem eventually_cmi (hν : IsFreeBoundaryState betaChi ν)
    (Y : Finset Sweep.Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, Y ⊆ layer m ∧ ∀ᶠ n in atTop, layer m ⊆ layer n ∧ ∀ᶠ k in atTop,
      cmi (shannon (data (sample n))) (block k Y) (block k (layer m \ Y))
        (block k (layer n \ layer m)) ≤ ε := by
  filter_upwards [angle hν Y (half_pos hε)] with m hm
  refine ⟨hm.1, ?_⟩
  filter_upwards [hm.2] with n hn
  refine ⟨hn.1, ?_⟩
  let M := layer m \ Y
  let Z := layer n \ layer m
  have hu : M ∪ Y = layer m := sdiff_union_of_subset hm.1
  have hd : Disjoint M Y := sdiff_disjoint
  have hdZ : Disjoint (M ∪ Y) Z := by rw [hu]; exact sdiff_disjoint.symm
  have hs : M ∪ Y ∪ Z ⊆ layer n := by
    rw [hu, union_comm]
    exact (sdiff_union_of_subset hn.1).subset
  have h := Prior.Square.information_limit (ν := sample n) hd hdZ
    (fun A hA => Prior.Square.sample_fine (Prior.Square.flat_box (hA.trans hs)))
  have hl := h.eventually_lt_const (hn.2.trans_lt (half_lt_self hε))
  filter_upwards [hl] with k hk
  change cmi (shannon _) (block k Y) (block k M) (block k Z) ≤ ε
  unfold cmi
  rw [union_comm (block k Y) (block k M), ← Plane.block_union, ← Plane.block_union,
    ← Plane.block_union]
  exact (sub_right_comm _ _ _).trans_le hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Remote
end
