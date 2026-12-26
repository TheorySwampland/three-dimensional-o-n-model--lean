module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Error

/-! The mixed Green expansion. The analytic argument is independent of the number
of doubled labels once the two remainder estimates have been supplied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed

open Filter MeasureTheory
open Tensor (point corner)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (Space)
open Selector
open Selector.Circle (skew skew_bounds look)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open scoped Topology ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n L : ℕ} {b : Fin n → Bool} {f : Fin N → ℝ} {g : Fin n → Fin N → ℝ}
  {p : Fin n → Space} {u : Space} {r ε : ℝ} {a : Fin 3} {W : ℕ → List (Label N)}

open Metric

/-- Expand one magnetic leg in the wells at the other sites. -/
theorem Context.expand (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hW : Located i p W) (he : Errors i j ν f W p u r) (hε : 0 < ε) (hr : 2 * ε ≤ r)
    (hp : ∀ k l, k ≠ l → 4 * r < ‖p k - p l‖) (hu : ∀ k, 4 * r < ‖u - p k‖)
    (ha : ∀ k, 4 * r < |u a - p k a|) (hL : ∀ k, ‖p k‖ + r < L) :
    Tendsto (fun R => mean i j ν R (leg f (corner R u) :: W R) -
      ∑ k, ‖u - p k‖⁻¹ * test i j ν f W L R (fun x => well ε (x - p k))) atTop (𝓝 0) := by
  have hr0 : 0 < r := by linarith
  have hδ := half_pos hr0
  choose C hC h1 using he.inner
  obtain ⟨D,hD,h2⟩ := he.outer
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have ht : Tendsto (fun e : ℝ => (∑ k, C k) * e ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun e : ℝ => e ^ (1/4 : ℝ)) (𝓝[>] 0) (𝓝 ((0:ℝ) ^ (1/4 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 (1/4) (.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0),mul_zero] using h1.const_mul (∑ k, C k)
  have h3 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < min 1 (ε/4) :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨e,h4,h5,h6⟩ := ((ht.eventually_lt_const (show 0 < η/3 by positivity)).and
    (h3.and self_mem_nhdsWithin)).exists
  have he0 : 0 < e := h6
  obtain ⟨he1,heε⟩ := lt_min_iff.mp h5
  have h7 : Tendsto (fun M : ℝ => D * (M/8) ^ (-(1/2):ℝ)) atTop (𝓝 0) := by
    have g := ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 8))).const_mul D
    rwa [mul_zero] at g
  obtain ⟨M,h8,hM⟩ := ((h7.eventually_lt_const (show 0 < η/3 by positivity)).and
    (eventually_ge_atTop (2 + 8*r + 2*‖p‖ + 2*‖u‖))).exists
  have nm := norm_nonneg p
  have nu := norm_nonneg u
  have hM0 : 0 < M := by linarith
  obtain ⟨L',hL'⟩ := exists_nat_gt (2 * M)
  have hL1 (k) : ‖p k‖ + 2 * ε < L' := by linarith [norm_le_pi_norm p k]
  have T1 := H.collar hf hW hδ (L := L') (by linarith) (a := a) (u := u) (fun k => by linarith [ha k])
  have T2 := H.split hf hW hδ (show 0 < 4 * e by positivity) hM0 (L := L') (by linarith)
    (fun k y hy => by
      rw [mem_closedBall,dist_eq_norm] at hy
      rw [mem_closedBall_zero_iff]
      linarith [norm_le_pi_norm p k,norm_le_norm_sub_add y (p k)])
    (fun k l hkl => disjoint_ball (by linarith [hp k l hkl])) u
  have T3 := tendsto_finsetSum Finset.univ fun k _ =>
    (H.well_change hf hW (show 0 < 4 * e by positivity) (by linarith) (hL1 k)
      (fun l => by
        by_cases hkl : l = k
        · exact Or.inl (by rw [hkl])
        · exact Or.inr (by linarith [hp l k hkl]))).const_mul ‖u - p k‖⁻¹
  have T := (T1.add T2).add T3
  simp only [mul_zero,add_zero,Finset.sum_const_zero] at T
  filter_upwards [Metric.tendsto_nhds.mp T (η/3) (by positivity),
    h2 M L' (by linarith) (by linarith) (by linarith) (by linarith),
    eventually_all.mpr fun k => h1 k e L' he0 he1.le (by linarith),eventually_ge_atTop 1]
    with R g1 g2 g3 hR
  have g4 : |∑ k, test i j ν f W L' R (remnant (r/2) (4*e) u (p k))| ≤ (∑ k, C k) * e ^ (1/4 : ℝ) := by
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => g3 k)
  have g5 (k) : source (r/2) (p k-u) = ‖u - p k‖⁻¹ := by
    rw [source_eq hδ (by rw [norm_sub_rev]; linarith [hu k]),norm_sub_rev]
  have g6 (k) : test i j ν f W L' R (fun x => well ε (x - p k)) =
      test i j ν f W L R (fun x => well ε (x - p k)) := by
    exact test_box _ _ _ _ _ hR (well_regular (s := true) hε (hL1 k)).2.2
      (well_regular (s := true) hε (show ‖p k‖ + 2 * ε < L by linarith [hL k])).2.2
  simp only [g5,g6,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib] at g1
  rw [Real.dist_eq,sub_zero,abs_lt] at g1 ⊢
  rw [abs_le] at g2 g4
  constructor <;> linarith [g1.1,g1.2,g2.1,g2.2,g4.1,g4.2]

/-- In particular the expansion holds for rows with at most two tensor sites. -/
theorem Context.expand_low (H : Context i j β ν) (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1)
    (hg : Admissible i g (doubles b)) (hb : (doubles b).card ≤ 2) (hε : 0 < ε) (hr : 2 * ε ≤ r)
    (hp : ∀ k l, k ≠ l → 4 * r < ‖p k - p l‖) (hu : ∀ k, 4 * r < ‖u - p k‖)
    (ha : ∀ k, 4 * r < |u a - p k a|) (hL : ∀ k, ‖p k‖ + r < L) :
    Tendsto (fun R => mean i j ν R (leg f (corner R u) :: position b g p R) -
      ∑ k, ‖u - p k‖⁻¹ * test i j ν f (position b g p) L R (fun x => well ε (x - p k)))
        atTop (𝓝 0) := by
  have hin : Function.Injective p := by
    intro k l he
    by_contra hkl
    have := hp k l hkl
    rw [he,sub_self,norm_zero] at this
    linarith
  exact H.expand hf (position_table hg hin) (H.errors hf hg hb (by linarith) hp hu)
    hε hr hp hu ha hL

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
