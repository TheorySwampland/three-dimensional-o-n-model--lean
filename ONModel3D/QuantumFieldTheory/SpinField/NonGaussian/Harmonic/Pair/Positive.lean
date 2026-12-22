module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Cube

/-! A bound at half the reference length and axial log convexity give strict positivity on every fixed annulus. Both bounds refer to the selected subsequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair

open Filter MeasureTheory QFTInfra.Foundation Threshold Qualification
open Spatial
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Point 2}
  {x y : α → Site} {η t : ℝ} {r R : ℕ}

theorem half_bound (h : Limit.Joint ν η f v) (b : Mode) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in f, reference ν b (2^(v a-1)) ≤ B * reference ν b (2^(v a)) := by
  have ht : Tendsto (fun a => (↑(2^(v a-1):ℕ):ℝ) / (2:ℝ)^(v a)) f (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.grows.eventually_ge_atTop 1] with a ha
    push_cast
    have he : (2:ℝ)^(v a-1)*2 = 2^(v a) := by rw [← pow_succ,Nat.sub_add_cancel ha]
    rw [div_eq_div_iff (by norm_num) (by positivity),one_mul,he]
  have hm := moving h b (axis_ne (by norm_num : (0:ℝ)<1/2)) (at_axis ht)
  let L := profile ν f v b (axisPoint (1/2))
  refine ⟨|L|+1,by positivity,?_⟩
  have hl : L < |L|+1 := (le_abs_self _).trans_lt (lt_add_one _)
  filter_upwards [hm.eventually (gt_mem_nhds hl)] with a ha
  exact (div_le_iff₀ (ref_pos h.free b _)).mp ha.le

theorem fixed_lower (h : Limit.Joint ν η f v) (b : Mode) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in f, ∀ x ∈ box (L*2^(v a)),
      c * reference ν b (2^(v a)) ≤ lattice ν b x := by
  obtain ⟨B,hB,hh⟩ := half_bound h b
  obtain ⟨c,hc,hg⟩ := propagate_lower (fun n => (ref_pos h.free b n).le)
    (antitone h.free b) (midpoint h.free b) zero_lt_one hB (3*L*2)
  refine ⟨c,hc,?_⟩
  filter_upwards [hh,h.grows.eventually_ge_atTop 1] with a ha hn x hx
  have he : 2*2^(v a-1) = (2:ℕ)^(v a) := by rw [← pow_succ',Nat.sub_add_cancel hn]
  have hu := hg (2^(v a-1)) _ (ref_pos h.free b _) ha (by rw [he,one_mul])
  rw [Nat.mul_assoc (3*L),he,Nat.mul_assoc] at hu
  exact hu.trans (below h.free b (Charge.Cube.l1_le hx))

theorem profile_pos [f.NeBot] (h : Limit.Joint ν η f v) (b : Mode) (hx : X ≠ 0) :
    0 < profile ν f v b X := by
  obtain ⟨L,hL⟩ := exists_nat_gt ‖X‖
  obtain ⟨c,hc,ha⟩ := fixed_lower h b L
  have ht := grid_limit h.grows (tendsto_const_nhds (x := X))
  refine hc.trans_le (ge_of_tendsto (moving h b hx ht) ?_)
  filter_upwards [ht.norm.eventually (gt_mem_nhds hL),ha] with a hg he
  apply (le_div_iff₀ (ref_pos h.free b _)).mpr
  apply he
  rw [Critical.mem_box_norm,Nat.cast_mul,Nat.cast_pow,Nat.cast_two]
  change ‖latticePoint (unit (v a)) (index (v a) X)‖ < (L:ℝ) at hg
  rw [show ‖latticePoint (unit (v a)) (index (v a) X)‖ =
    unit (v a) * ‖index (v a) X‖ from Critical.norm_sample_site ⟨_,unit_pos _⟩ _,
    unit,← div_eq_inv_mul] at hg
  exact (div_lt_iff₀ (by positivity)).mp hg |>.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair
end
