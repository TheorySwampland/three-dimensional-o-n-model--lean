module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-!
# A growing stencil on the original mesh

At each fixed positive physical width the grid limit is taken first.
Choosing the accuracy index sufficiently slowly gives one diverging
schedule on the entire mesh sequence, without deleting any term.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

namespace Recovery

variable {a : ℕ → Spacing} {t : ℝ}

/-- Round upwards by at most one cell, keeping every width positive. -/
theorem exists_fixed_width (ha : Vanishing a) (ht : 0 < t) :
    ∃ R : ℕ → ℕ+, Tendsto R atTop atTop ∧
      Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t) := by
  obtain ⟨h₁, h₂⟩ := floor_radius ha ht
  refine ⟨fun k => ⌊t * (a k).val⁻¹⌋₊.succPNat, tendsto_atTop.mpr fun r => ?_, ?_⟩
  · filter_upwards [h₁.eventually (eventually_ge_atTop r.val)] with k hk
    exact (PNat.coe_le_coe _ _).mp (hk.trans (Nat.le_succ _))
  · have hh := h₂.add ha
    rw [add_zero] at hh
    refine hh.congr fun k => ?_
    simp only [Nat.succPNat_coe, Nat.cast_succ, mul_add, mul_one]

/-- If each requested accuracy is eventually attainable, it can be attained
along an unbounded sequence of accuracy indices. -/
theorem slow_index {P : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ k in atTop, P j k) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ k in atTop, P (j k) k := by
  classical
  let j := fun k => Nat.findGreatest (fun m => P m k) k
  refine ⟨j, tendsto_atTop.mpr (fun m => ?_), ?_⟩
  · filter_upwards [eventually_ge_atTop m, h m] with k hmk hk
    exact Nat.le_findGreatest (P := fun j => P j k) hmk hk
  · filter_upwards [h 0] with k hk
    exact Nat.findGreatest_spec (P := fun j => P j k) (Nat.zero_le k) hk

variable {D : Calibration} {f : ℕ → ℕ+ → ℝ} {g : ℝ → ℝ} {v : ℝ}

private theorem attainable (ha : Vanishing a) (hg : Tendsto g (𝓝[>] 0) (𝓝 v))
    (hrow : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R : ℕ → ℕ+, Tendsto R atTop atTop →
      Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t) →
        Tendsto (fun k => f k (R k)) atTop (𝓝 (g t)))
    (j : ℕ) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ k in atTop, ∃ r : ℕ+, j ≤ r.val ∧ (a k).val * r.val ≤ d ∧ dist v (f k r) ≤ d := by
  have hsmall : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u ∧ u < d :=
    Eventually.and self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd))
  obtain ⟨u, ⟨hu, hud⟩, h₁, h₂⟩ :=
    (hsmall.and (hrow.and (Metric.tendsto_nhds.1 hg _ (half_pos hd)))).exists
  obtain ⟨R, hR, ht⟩ := exists_fixed_width ha hu
  filter_upwards [(tendsto_PNat_val_atTop_atTop.comp hR).eventually (eventually_ge_atTop j),
    ht.eventually_le_const hud, Metric.tendsto_nhds.1 (h₁ R hR ht) _ (half_pos hd)]
    with k hk hk' he
  refine ⟨R k, hk, hk', ?_⟩
  rw [dist_comm]
  exact (dist_triangle _ (g u) _).trans (by linarith)

/-- Select an allowed growing schedule realizing the iterated split limit. -/
theorem exists_growing (D : Calibration) (ha : Vanishing a)
    (hg : Tendsto g (𝓝[>] 0) (𝓝 v))
    (hrow : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R : ℕ → ℕ+, Tendsto R atTop atTop →
      Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t) →
        Tendsto (fun k => f k (R k)) atTop (𝓝 (g t))) :
    ∃ R : ℕ → ℕ+, Fits D a (.growing R) ∧
      Tendsto (fun k => f k (R k)) atTop (𝓝 v) := by
  let d := fun j : ℕ => 1 / ((j : ℝ) + 1)
  let P := fun j k (r : ℕ+) => j ≤ r.val ∧ (a k).val * r.val ≤ d j ∧ dist v (f k r) ≤ d j
  have hh (j) : ∀ᶠ k in atTop, ∃ r, P j k r :=
    attainable ha hg hrow j (d j) (by unfold d; positivity)
  obtain ⟨j, hj, hp⟩ := slow_index (P := fun i k => ∃ r, P i k r) hh
  have hsel (k) : ∃ r, (∃ s, P (j k) k s) → P (j k) k r := by
    by_cases h : ∃ s, P (j k) k s
    · obtain ⟨s, hs⟩ := h
      exact ⟨s, fun _ => hs⟩
    · exact ⟨1, fun hs => (h hs).elim⟩
  choose R hR using hsel
  have hgood : ∀ᶠ k in atTop, P (j k) k (R k) := hp.mono fun k hk => hR k hk
  have hd : Tendsto (fun k => d (j k)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hj
  refine ⟨R, ⟨tendsto_atTop.mpr (fun m => ?_), ?_⟩, ?_⟩
  · filter_upwards [hgood, hj.eventually (eventually_ge_atTop m.val)] with k hk hm
    exact (PNat.coe_le_coe _ _).mp (hm.trans hk.1)
  · exact squeeze_zero' (.of_forall fun k => mul_nonneg (a k).property.le (Nat.cast_nonneg _))
      (hgood.mono fun _ hk => hk.2.1) hd
  · exact (tendsto_const_nhds (x := v)).congr_dist
      (squeeze_zero' (.of_forall fun _ => dist_nonneg) (hgood.mono fun _ hk => hk.2.2) hd)

end Recovery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
