module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Cluster
import all ONModel3D.QuantumFieldTheory.SpinField.Critical.Cluster

/-! Separation of two words uniformly in the row temperature, then removal
of the compact support restriction by a uniform word-square estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (clusterTensor translateTest norm_latticePoint_translationSite_sub_le
    eventually_spatialAtInfinity_iff)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {m : ℕ}

theorem Joint.clusterGap_compact_bound (h : Joint ν a M)
    (l : Fin n → Fin N) (q : Fin m → Fin N) {R : ℝ} (hR : 0 ≤ R)
    (f : Test 2 n) (g : Test 2 m)
    (hf : ∀ x, f x ≠ 0 → ‖x‖ ≤ R) (hg : ∀ x, g x ≠ 0 → ‖x‖ ≤ R)
    (v : Point 2) (hv : 8 * (R + 3) ≤ ‖v‖) :
    ‖clusterGap M l q f g v‖ ≤ 4 * (600 * (R + 3) / ‖v‖) *
      Real.sqrt (Critical.wordSquare M l f * Critical.wordSquare M q g) := by
  apply h.clusterGap_le_of_eventually
  filter_upwards [jointFilter_fst.eventually
    (Tendsto.eventually_le_const zero_lt_one h.vanishing)] with p hsmall
  let b := a p.1
  have hb : b.val ≤ 1 := hsmall
  obtain ⟨hsep,hbound⟩ := reading_separation hb hR
    (norm_latticePoint_translationSite_sub_le b.property v) hv
  exact (cross_le_of_separated (h.rows p.1).reflected (continuous_word (ν p.1) b p.2 l f)
    (continuous_word (ν p.1) b p.2 q (translateTest (-v) g))
    (word_near_zero (ν p.1) hb _ _ _ hf) (word_near_translation (ν p.1) hb _ _ _ hg v) hsep).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num))
      (Real.sqrt_nonneg _))

theorem Joint.compact_cluster (h : Joint ν a M)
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
  exact h.clusterGap_compact_bound l q hR f g hF hG v hv

theorem Joint.tendsto_clusterGap (h : Joint ν a M)
    (l : Fin n → Fin N) (q : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m) :
    Tendsto (clusterGap M l q f g) (cocompact (Point 2)) (𝓝 0) := by
  apply cluster_dense (fun u => clusterGap M l q u g)
    (b := fun u => 4 * Real.sqrt (Critical.wordSquare M l u * Critical.wordSquare M q g))
  · simpa using (((h.wordSquare_zero l).mul_const (Critical.wordSquare M q g)).sqrt.const_mul 4)
  · intro u w v
    rw [← clusterGap_sub_left]
    exact h.clusterGap_le _ _ _ _ _
  intro u hu
  apply cluster_dense (clusterGap M l q u)
    (b := fun w => 4 * Real.sqrt (Critical.wordSquare M l u * Critical.wordSquare M q w))
  · simpa using (((h.wordSquare_zero q).const_mul (Critical.wordSquare M l u)).sqrt.const_mul 4)
  · intro w z v
    rw [← clusterGap_sub_right]
    exact h.clusterGap_le _ _ _ _ _
  exact fun w hw => h.compact_cluster l q u w hu hw

theorem Joint.cluster (h : Joint ν a M)
    (n m : ℕ) (l : Fin n → Fin N) (q : Fin m → Fin N)
    (f : Test 2 n) (g : Test 2 m) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ v : Point 2, v 0 = 0 →
      R ^ 2 < ∑ i : Fin 2, (v i.succ) ^ 2 →
      ∀ t : Test 2 (n+m),
        (∀ x, t x = f (fun i => x (Fin.castAdd m i)) * g (fun j => x (Fin.natAdd n j) - v)) →
        ‖M (n+m) (Fin.append l q) t - M n l f * M m q g‖ < ε := by
  have ht := (h.tendsto_clusterGap l q f g).mono_left spatial_cocompact
  obtain ⟨R,hR,hb⟩ := eventually_spatialAtInfinity_iff.mp (Metric.tendsto_nhds.mp ht ε hε)
  refine ⟨R,hR,fun v hv hv' t htest => ?_⟩
  have ht' : t = clusterTensor f g v := SchwartzMap.ext htest
  rw [ht']
  simpa only [dist_zero_right,clusterGap] using hb v hv hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
