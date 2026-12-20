module

public import ONModel3D.StatisticalMechanics.LayerChain.Root

/-! Interior roots for the layer chain of center-plane/short.md, lines
22–30. The inner cube admits every fixed window once the radius is
large enough. A transverse window is read back on the central plane. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter PhaseDiagram
open scoped Topology

variable {n : ℕ} {x y : Site}

private theorem add_mem_outer (hx : x ∈ box n) (hy : y ∈ box n) :
    x + y ∈ box (2*n+1) := by
  rw [Pressure.box_mem_iff] at hx hy ⊢
  intro j
  rw [Pi.add_apply]
  have := hx j
  have := hy j
  omega

theorem eventually_interior (V : Finset Site) :
    ∀ᶠ n in atTop, ∀ x ∈ box n, move x V ⊆ box (2*n+1) := by
  filter_upwards [eventually_subset_box V] with n hV x hx z hz
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hz
  exact add_mem_outer hx (hV hy)

theorem boundary_ratio :
    Tendsto (fun n => ((box (2*n+1) \ box (2*n)).card : ℝ) / (box n).card)
      atTop (𝓝 0) := by
  have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have ht := ((tendsto_box_collar 1).comp hd).const_mul 8
  simp only [Function.comp_apply, mul_zero] at ht
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) ht
  have hle : (box (2*n)).card ≤ 8 * (box n).card := by
    rw [Pressure.box_card, Pressure.box_card, show (8 : ℕ) = 2^3 by decide, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) 3
  have hr : ((box (2*n)).card : ℝ) ≤ 8 * (box n).card := by exact_mod_cast hle
  have hp (r : ℕ) : 0 < ((box r).card : ℝ) := by rw [Pressure.box_card]; positivity
  have hs := Finset.card_le_card (Pressure.box_succ (2*n))
  rw [Finset.card_sdiff_of_subset (Pressure.box_succ _), Nat.cast_sub hs,
    ← mul_div_assoc, div_le_div_iff₀ (hp _) (hp _), mul_comm (8 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr (Nat.cast_le.mpr hs))

theorem axis_translate_mem {k : Fin 3} (hx : x ∈ box n) (hy : y ∈ box n) (hy0 : y k = 0) :
    x + y - Pi.single k (x k) ∈ box (2*n+1) ∧ (x + y - Pi.single k (x k) : Site) k = 0 := by
  have he : (x + y - Pi.single k (x k) : Site) k = 0 := by simp [hy0]
  refine ⟨Pressure.box_mem_iff _ _ |>.mpr fun i => ?_, he⟩
  by_cases hi : i = k
  · rw [hi, he]
    omega
  · rw [Pi.sub_apply, Pi.single_eq_of_ne hi, sub_zero]
    exact (Pressure.box_mem_iff _ _).mp (add_mem_outer hx hy) i

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
