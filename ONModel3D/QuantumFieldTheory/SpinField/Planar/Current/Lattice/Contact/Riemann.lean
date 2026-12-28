module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Pairing

/-!
# The whole pairing as one integral

A compactly supported current test meets finitely many bonds. Its mean
over a bond is bounded by the maximum of the test and converges to the
value of the test at the current position.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Stress (position)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
  {F : LatticeFamily} {a : Spacing} {i : Fin 3} {h : RealTest} {n : ℕ} {f : Fin n → SpinTest 2}
  {x : Site} {M c ε : ℝ}

theorem norm_step (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 a.val) :
    ‖(Pi.single i t : Point 2)‖ ≤ a.val := by
  rw [Pi.norm_single, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact ht.2

theorem bondAngle_far (hM : ∀ y ∈ tsupport ⇑h, ‖y‖ ≤ M)
    (hx : M + a.val < ‖position a x‖) : bondAngle a i x h = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have hn := norm_sub_le (position a x + Pi.single i t) (Pi.single i t : Point 2)
  rw [add_sub_cancel_right] at hn
  exact hx.not_ge (hn.trans (add_le_add (hM _ hm) (norm_step i ht)))

theorem bondMean_near (hb : ∀ t ∈ Set.Icc 0 a.val, |h (position a x + Pi.single i t) - c| ≤ ε) :
    |bondMean a i h x - c| ≤ ε := by
  have ha := a.property
  have hv : (volume : Measure ℝ).real (Set.Icc 0 a.val) = a.val := by
    rw [Real.volume_real_Icc_of_le ha.le, sub_zero]
  have hc : Continuous fun t : ℝ => h (position a x + Pi.single i t) :=
    h.continuous.comp (continuous_step _ i)
  have he : bondMean a i h x - c =
      a.val⁻¹ * ∫ t in Set.Icc 0 a.val, (h (position a x + Pi.single i t) - c) := by
    rw [integral_sub (hc.integrableOn_Icc) (continuous_const.integrableOn_Icc),
      setIntegral_const, hv, smul_eq_mul, mul_sub, inv_mul_cancel_left₀ ha.ne']
    rfl
  have hn := norm_setIntegral_le_of_norm_le_const (μ := volume)
    (isCompact_Icc (a := (0 : ℝ)) (b := a.val)).measure_lt_top
    fun t ht => (Real.norm_eq_abs _).trans_le (hb t ht)
  rw [hv, Real.norm_eq_abs] at hn
  rw [he, abs_mul, abs_of_pos (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_comm a.val]
  exact hn

theorem bondMean_le (hM : ∀ y, |h y| ≤ M) : |bondMean a i h x| ≤ M := by
  simpa only [sub_zero] using bondMean_near (c := 0) fun t _ => by
    simpa only [sub_zero] using hM (position a x + Pi.single i t)

/-- The mean over a bond recovers the test at the current position. -/
theorem bondMean_tendsto {b : ℕ → Spacing} (hb : Vanishing b) (i : Fin 3) (h : RealTest)
    (y : Point 2) :
    Tendsto (fun k => bondMean (b k) i h (Collision.cell (b k) y)) atTop (𝓝 (h y)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.mp h.continuous.continuousAt (ε / 2) (half_pos hε)
  filter_upwards [hb.eventually (gt_mem_nhds (half_pos hδ))] with k hk
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [Real.dist_eq]
  refine bondMean_near fun t ht => (Real.dist_eq _ _).symm.trans_le (hd ?_).le
  rw [dist_eq_norm, add_sub_right_comm]
  refine (norm_add_le _ _).trans_lt ?_
  linarith [position_cell (b k) y, norm_step i ht]

theorem sample_eq_zero {l : Fin n → Fin 2} {y : Config 2 n} {k : Fin n} (hk : f k (y k) = 0) :
    sample f l y = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk]; rfl)

/-- The infinite bond sum is one integral over the current and spin positions. -/
theorem pairing_eq_integral (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hF : IsLatticeField z F) (a : Spacing) (i : Fin 3)
    (hh : HasCompactSupport ⇑h) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    latticePairing ν F a i h f =
      ∫ X : Config 2 (n + 1), term ν z a i h f (Collision.cell a ∘ X) := by
  obtain ⟨M, _, hM⟩ := hh.isBounded.exists_pos_norm_le
  let S := (finite_sites a (isCompact_closedBall (0 : Point 2) (M + a.val))).toFinset
  have hS (x : Site) (hx : x ∉ S) : bondAngle a i x h = 0 := by
    refine bondAngle_far hM (lt_of_not_ge fun hle => hx ?_)
    exact (finite_sites a (isCompact_closedBall _ _)).mem_toFinset.mpr
      (mem_closedBall_zero_iff.mpr hle)
  choose s hs using fun k => exists_sites a (hf k)
  let e := (Fin.consEquiv fun _ : Fin (n + 1) => Site).toEmbedding
  let U := (S ×ˢ Fintype.piFinset s).map e
  have hU (p : Fin (n + 1) → Site) (hp : p ∉ U) : term ν z a i h f p = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h0 : p 0 ∈ S
    · have hk : ∃ k, p (Fin.succ k) ∉ s k := by
        by_contra hn
        push Not at hn
        exact hp (Finset.mem_map.mpr ⟨(p 0, Fin.tail p), Finset.mem_product.mpr
          ⟨h0, Fintype.mem_piFinset.mpr hn⟩, Fin.cons_self_tail p⟩)
      obtain ⟨k, hk⟩ := hk
      rw [sample_eq_zero (k := k) (hs k _ hk), mul_zero, zero_mul]
    · rw [bondMean, hS _ h0, mul_zero, zero_mul, zero_mul]
  rw [integral_cells a (term ν z a i h f) hU, Finset.sum_map, Finset.sum_product, latticePairing,
    tsum_eq_sum fun x hx => by rw [hS x hx, zero_mul], Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => bond_eq_sum hF hs x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
