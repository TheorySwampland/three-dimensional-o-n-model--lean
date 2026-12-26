module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mask.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.CriticalCut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Simon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Endpoint.Volume
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Terminal

/-! A fixed-sink Simon cut on an arbitrary induced free graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold

open QuantumFieldTheory.SpinField
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge Planar.Scaling.Endpoint
open Planar.IntegerCharge.Growth.Stop (sink)
open Directional (adjacent mem_adjacent)
open Mask (ν G pair)

variable {R : ℕ} {t : Site → ℝ} {S : Finset Site}

theorem G_nonneg (x : Site) : 0 ≤ G x :=
  NonGaussian.Threshold.twoPoint_nonneg (PhaseDiagram.XY.freeState_free betaChi_pos.le) x

/-- Enlarge the masked graph to the union with the box. Since the squared
radii vanish outside the box, the enlarged response is the interior one. -/
private theorem response_le_inside (ht : 0 ≤ t) (hz : ∀ x ∉ box R, t x = 0)
    (ho : (0 : Site) ∈ S) (u : ↥S) :
    response (freeGraph betaChi_pos.le S) (fun i => t i.val) ⟨0, ho⟩ u ≤ inside R t u.val := by
  let Λ := S ∪ box R
  have hs : S ⊆ Λ := Finset.subset_union_left
  have hb : box R ⊆ Λ := Finset.subset_union_right
  exact (response_subset betaChi_pos.le hs t ht ⟨0, hs ho⟩ ⟨u.val, hs u.property⟩ ho
    u.property).trans_eq (response_inside hb hz (hs ho) _)

private theorem jump (F : Site → Site → ℝ) (hF : ∀ x y, 0 ≤ F x y)
    (hz : ∀ x ∉ box R, ∀ y, F x y = 0) :
    (∑ u, ∑ v, (freeGraph betaChi_pos.le S).jump u v * F u.val v.val) ≤
      3 * betaChi * ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, F x y := by
  have he : ∑ u : ↥S, ∑ y ∈ adjacent u.val, F u.val y =
      ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x, F x y := by
    rw [Finset.sum_coe_sort S (fun x => ∑ y ∈ adjacent x, F x y)]
    exact (Finset.sum_subset Finset.inter_subset_right fun x hx h =>
      Finset.sum_eq_zero fun y _ => hz x (fun h' => h (Finset.mem_inter.mpr ⟨h', hx⟩)) y).symm
  rw [← he, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  have hn := Finset.sum_nonneg (s := adjacent u.val) fun y _ => hF u.val y
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (freeGraph_sum_jump_le betaChi_pos.le S u) hn)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hj : (freeGraph betaChi_pos.le S).jump u v = 0
  · rw [hj, zero_mul, zero_mul]
  have hv : v.val ∈ adjacent u.val := by
    obtain ⟨i, hi⟩ := freeGraph_jump betaChi_pos.le S hj
    exact mem_adjacent.mpr ⟨i, hi.imp_right fun he => eq_sub_of_add_eq he.symm⟩
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun y _ => hF u.val y) hv)
    (Graph.jump_nonneg _ u v)

/-- Only the initial vertex of the last jump must be retained by the mask. -/
theorem cut (hR : 0 < R) (S : Finset Site) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : ∀ x ∉ box R, t x = 0) :
    pair S 0 (sink R) ≤ G (sink R) * (1 - t 0) +
      3 * betaChi * ∑ x ∈ box R ∩ S, ∑ y ∈ adjacent x,
        inside R t x * (1 - t y) * G (sink R - y) := by
  let F (x y : Site) := inside R t x * (1 - t y) * G (sink R - y)
  have hF (x y) : 0 ≤ F x y :=
    mul_nonneg (mul_nonneg (inside_nonneg _ _ _) (sub_nonneg.mpr (ht' y))) (G_nonneg _)
  have hzero (x) (hx : x ∉ box R) (y) : F x y = 0 := by simp [F, inside, hx]
  have hb : sink R ∉ box R := by
    intro h
    have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h 0)).2
    rw [sink, Pi.single_eq_same] at hu
    omega
  rw [pair, freeResponse, mul_comm (G _)]
  split
  · rename_i h
    let g := freeGraph betaChi_pos.le S
    have hν := PhaseDiagram.XY.freeState_free betaChi_pos.le
    refine (simon g (fun i => t i.val) (fun i => ht i.val) (fun i => ht' i.val)
      ⟨0, h.1⟩ ⟨sink R, h.2⟩ (hz _ hb)).trans (add_le_add ?_ (le_trans ?_ (jump F hF hzero)))
    · have hh := response_le_twoPoint hν le_rfl (Λ := S) ⟨0, h.1⟩ ⟨sink R, h.2⟩
      rw [sub_zero] at hh
      exact mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (ht' 0))
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    have ha := mul_le_mul_of_nonneg_left (response_le_inside ht hz h.1 u) (g.jump_nonneg u v)
    have hc := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr (ht' v.val))
    exact (mul_le_mul hc (response_le_twoPoint hν le_rfl v ⟨sink R, h.2⟩)
      (response_nonneg _ _ _ _) (mul_nonneg (mul_nonneg (g.jump_nonneg u v)
        (inside_nonneg R t u.val)) (sub_nonneg.mpr (ht' v.val)))).trans_eq
      (by simp only [F, G, ν, g, Pi.one_apply, mul_assoc])
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr (ht' 0)) (G_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) betaChi_pos.le)
        (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hF x y))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Fold
end
