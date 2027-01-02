module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.High
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Cost.Sweep

/-! One new edge can increase the maximum in only one ancestor. The other ancestor terms remain unchanged, regardless of the size of the trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join

open Finset
open Translation.Placement (ancestor)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center index tile_dist index_mem)
open scoped Classical

variable {H r u δ : ℝ} {m i j : ℕ} {x y z q : Site}
    {U V Y Z Q : Finset Site}
local notation "W₀" => (width m : ℝ)

set_option maxHeartbeats 800000

variable {c : ℝ}

theorem high_edge (hi : i ≤ j) (hy : y ∈ U) (h : ‖x-y‖ ≤ H) :
    high m i j q (insert x U) ≤ high m i j q U +
      if ancestor m (j-i) x = q then W₀^i*H else 0 := by
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  have hn : 0 ≤ W₀^i * H := mul_nonneg (pow_pos hb i).le ((norm_nonneg _).trans h)
  have hm : high m i j q U ≤ high m i j q U +
      if ancestor m (j-i) x = q then W₀^i*H else 0 :=
    le_add_of_nonneg_right (ite_nonneg hn le_rfl)
  refine high_le (high_nonneg.trans hm) ?_
  intro z hz
  rcases mem_insert.mp hz with hx|hz
  · subst z
    by_cases he : ancestor m (j-i) x = q
    · rw [ite_eq_left he]
      exact (move_le (i := i) (j := j) h q).trans (add_le_add_left (high_at hy) _)
    exact (le_of_not_gt fun hn' => he (identifies hi hn')).trans (high_nonneg.trans hm)
  exact (high_at hz).trans hm

theorem potential_edge (hi : i ≤ j) (hy : y ∈ U) (h : ‖x-y‖ ≤ H) :
    potential m i j Q (insert x U) ≤ potential m i j Q U + W₀^i*H := by
  unfold potential
  refine (sum_le_sum (fun q (_ : q ∈ Q) => high_edge (m := m) (q := q) hi hy h)).trans ?_
  rw [sum_add_distrib,sum_ite_eq]
  have hb : 0 < W₀ := Nat.cast_pos.mpr (width_pos m)
  refine add_le_add_right ?_ _
  split
  · exact le_rfl
  exact mul_nonneg (pow_pos hb i).le ((norm_nonneg _).trans h)

theorem potential_step (hi : i < j) (m : ℕ) {M : Finset Site}
    (hv : ∀ x ∈ V, ancestor m (j-i) x ∉ Q) (hd : Linked H ((U ∪ V).image (index 0 m)) M) :
    potential m (i+1) j Q ((U ∪ V).image (index 0 m) ∪ M) ≤
      potential m i j Q U + M.card*((width m:ℝ)^(i+1)*H) := by
  refine (hd.sweep (potential m (i+1) j Q) ?_).trans
    (add_le_add_left (potential_parent hi.le hv) _)
  exact fun _ _ _ hy he => potential_edge hi hy he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop.Join
end
