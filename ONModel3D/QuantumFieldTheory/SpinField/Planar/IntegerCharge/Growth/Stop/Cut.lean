module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Cut.Volume
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop.Simon
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Terminal

/-! First stopping with a fixed sink, large-charge/foldcharge.md (2)–(4).
The two costs are bounded in the same finite graph. The barrier constant
uses only the lattice jump bound, uniformly in the box and sink. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop

open Filter NonGaussian Bridge
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open StatisticalMechanics (free_unique eventually_subset_box)

private theorem sink_outside {R : ℕ} (hR : 16 ≤ R) : sink R ∉ box R := by
  intro h
  have hu := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp h 0)).2
  rw [sink, Pi.single_eq_same] at hu
  omega

/-- Exhaust the graph with the sink held at distance 3R. The shallow
cost keeps the ordinary response to the sink and the deep cost retains
the double insertion at the visited site. -/
theorem cut {ν : State} (hν : IsFreeBoundaryState betaChi ν) : Cut ν := by
  let D := 2 * Real.exp (2 * (3 * betaChi + 1)^2)
  have hD : 0 < D := mul_pos two_pos (Real.exp_pos _)
  refine ⟨3 * betaChi, D, mul_pos (by norm_num) betaChi_pos, hD, ?_⟩
  intro R hR t s η h0 h1 ht hs hη hs0 hz h
  have hl := tendsto_freeResponse betaChi_pos.le eventually_subset_box 0 (sink R)
  rw [sub_zero, ← free_unique hν free_at_chi] at hl
  refine le_of_tendsto hl ?_
  filter_upwards [eventually_subset_box (insert (sink R) (box R))] with n hn
  have hsub : box R ⊆ box n := fun _ hx => hn (Finset.mem_insert_of_mem hx)
  have ho : (0 : Site) ∈ box n := hsub (by simp [box, Fintype.mem_piFinset])
  have hb : sink R ∈ box n := hn (Finset.mem_insert_self _ _)
  let g := freeGraph betaChi_pos.le (box n)
  have H : Barrier g ⟨sink R, hb⟩ D :=
    barrier g _ (freeGraph_sum_jump_le betaChi_pos.le _)
  have hc := simon g (fun i => t i.val) (fun i => h0 i.val) (fun i => h1 i.val)
    ⟨0, ho⟩ ⟨sink R, hb⟩ (ht _ (sink_outside hR)) (fun i => s i.val) (fun i => η i.val)
    (fun i => hs i.val) (fun i => hη i.val) (fun i => h i.val) H
  rw [hs0, zero_mul, zero_add] at hc
  rw [freeResponse, dite_eq_left ⟨ho, hb⟩]
  exact hc.trans (add_le_add (Cut.jump_le hν hsub ho hb hs ht)
    (mul_le_mul_of_nonneg_left (Cut.mark_le hν hsub ho hb hη hz) hD.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Stop
