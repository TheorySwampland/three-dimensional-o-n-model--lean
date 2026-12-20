module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! Cluster estimates for a pair of compact joint tests, with no
restriction on the labels, diagonals within a block or the time order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translateTest translationSite norm_latticePoint_translationSite_sub_le)
open scoped Topology

variable {N : ℕ+} {n m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {L : Filter (ℕ × ℕ)}

/-- The correlation estimate is independent of the mesh, the initial
cutoff and the direction of translation. -/
theorem JointConvergence.clusterGap_compact_bound (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin n → Fin N) (q : Fin m → Fin N) {R : ℝ} (hR : 0 ≤ R)
    (f : Test 2 n) (g : Test 2 m)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (hg : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (v : Point 2) (hv : 8 * (R + 3) ≤ ‖v‖) :
    ‖clusterGap M l q f g v‖ ≤ 4 * (600 * (R + 3) / ‖v‖) *
      Real.sqrt (Critical.wordSquare M l f * Critical.wordSquare M q g) := by
  apply h.clusterGap_le_of_eventually hr.stationary hp he ha
  filter_upwards [(jointFilter_fst.mono_left h.le).eventually
    (Tendsto.eventually_le_const zero_lt_one ha)] with p hsmall
  let b := a p.1
  have hb : b.val ≤ 1 := hsmall
  obtain ⟨hsep,hbound⟩ := reading_separation hb hR
    (norm_latticePoint_translationSite_sub_le b.property v) hv
  exact (cross_le_of_separated hr (continuous_word ν b p.2 l f)
    (continuous_word ν b p.2 q (translateTest (-v) g))
    (word_near_zero ν hb _ _ _ hf) (word_near_translation ν hb _ _ _ hg v) hsep).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num))
      (Real.sqrt_nonneg _))

theorem JointConvergence.compact_cluster (h : JointConvergence ν a M L)
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : HasPositiveSpinMoments ν)
    (he : HasComponentPressure ν) (ha : Vanishing a)
    (l : Fin n → Fin N) (q : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m)
    (hf : HasCompactSupport ⇑f) (hg : HasCompactSupport ⇑g) :
    Tendsto (clusterGap M l q f g) (cocompact (Point 2)) (𝓝 0) := by
  obtain ⟨r,hr'⟩ := hf.isBounded.exists_norm_le
  obtain ⟨s,hs'⟩ := hg.isBounded.exists_norm_le
  let R := max 0 (max r s)
  have hR : 0 ≤ R := le_max_left _ _
  have hF (x) (hx : f x ≠ 0) : ‖x‖ ≤ R :=
    (hr' x (subset_tsupport _ hx)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hG (x) (hx : g x ≠ 0) : ‖x‖ ≤ R :=
    (hs' x (subset_tsupport _ hx)).trans ((le_max_right _ _).trans (le_max_right _ _))
  let C := Real.sqrt (Critical.wordSquare M l f * Critical.wordSquare M q g)
  have hnorm : Tendsto (fun v : Point 2 => ‖v‖) (cocompact (Point 2)) atTop :=
    tendsto_norm_cocompact_atTop
  have ht : Tendsto (fun v : Point 2 => 4 * (600 * (R + 3) / ‖v‖) * C)
      (cocompact (Point 2)) (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (((tendsto_const_nhds (x := 600*(R+3))).div_atTop hnorm).const_mul 4).mul_const C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hnorm.eventually (eventually_ge_atTop (8 * (R+3)))] with v hv
  exact h.clusterGap_compact_bound hr hp he ha l q hR f g hF hG v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
