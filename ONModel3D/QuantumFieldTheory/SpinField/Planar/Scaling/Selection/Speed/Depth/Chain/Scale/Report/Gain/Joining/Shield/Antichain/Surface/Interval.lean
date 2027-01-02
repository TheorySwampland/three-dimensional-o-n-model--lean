module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Chart
import Mathlib.Tactic.Ring

/-! An arbitrary global dilation preserves the selection of the covering interval. A bounded offset at the original site is also affordable there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Set Metric
open scoped Classical
open Shield.Frontier.Letter.Physical.Ancestor (names)
open Shield.Lattice (size size_pos point point_eq centerAt locate)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
variable {m ℓ N i h j : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {b c C D r : ℝ} {z : Space} {o : Shield.Lattice.Space}
set_option maxHeartbeats 900000

theorem scaled (h₀ : i ≤ h) (hw : c*(width m:ℝ) ≤ C) (hb : 0 < b)
    (hi : c * (b*size m ℓ N i) ≤ r) (hr : r ≤ C * (b*size m ℓ N h)) :
    ∃ j ∈ Finset.Icc i h, c * (b*size m ℓ N j) ≤ r ∧ r ≤ C * (b*size m ℓ N j) := by
  rw [mul_left_comm,mul_comm b] at hi hr
  let h' := (le_div_iff₀ hb).mpr hi
  let h'' := (div_le_iff₀ hb).mpr hr
  obtain ⟨j,hj,h₁,h₂⟩ := band h₀ hw h' h''
  refine ⟨j,hj,?_,?_⟩
  · rw [mul_left_comm,mul_comm b]
    exact (le_div_iff₀ hb).mp h₁
  rw [mul_left_comm,mul_comm b]
  exact (div_le_iff₀ hb).mp h₂

theorem offset (hm : 0 < m) (hb : 0 < b) (hC : 1 ≤ C) (x : L.Index) (y : Space)
    (hj : L.level x ≤ j)
    (hy : dist y (placed z o b (point L ℓ N x)) ≤ (C-1)*(b*size m ℓ N (L.level x))) :
    dist y (near z o b m ℓ N (j,index 0 (Experiment.Layout.radius m ℓ j) (L.position ℓ x))) ≤
      C*(b*size m ℓ N j) := by
  have hs := (Shield.Lattice.size_strict (ℓ:=ℓ) (N:=N) hm).monotone hj
  have hu := hy.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hs hb.le) (sub_nonneg.mpr hC))
  refine (dist_triangle _ _ _).trans
    ((add_le_add hu (ancestral_dist hb x j)).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
