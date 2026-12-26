module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Collar

/-! The expansion into wells and the near and far errors. These identities use only
linearity in the test function and the mixed version of separate harmonicity. -/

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
  {L m : ℕ} {κ Λ : ℝ} {f : Fin N → ℝ} {p : Fin m → Space}
  {φ ψ : Space → ℝ} {u : Space}

open Metric Set
open Tensor (point_apply point_sub abs_apply_le)
open QuantumFieldTheory.SpinField.OrderedPhase.Newton (laplacian compact_laplacian continuous_laplacian)
variable {W : ℕ → List (Label N)} {δ ε ε' M : ℝ}

theorem well_difference (p : Space) (hε : 0 < ε) (hε' : ε ≤ ε') (hL : ‖p‖ + 2 * ε' < L) :
    ∃ ψ : Space → ℝ, ContDiff ℝ 2 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ ball 0 L ∧
      tsupport ψ ⊆ {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε'} ∧
      (fun x => well ε (x - p)) - (fun x => well ε' (x - p)) =
        (-(4 * Real.pi)⁻¹) • laplacian ψ := by
  have hε0 := hε.trans_le hε'
  let φ : Space → ℝ := fun y => cap ε y + (-1) * cap ε' y
  have hφ : ContDiff ℝ 2 φ := (contDiff_cap ε).add (contDiff_const.mul (contDiff_cap ε'))
  let ψ : Space → ℝ := fun y => φ (y - p)
  have hc : Continuous fun x : Space => ‖x - p‖ := (continuous_id.sub continuous_const).norm
  have hs : tsupport ψ ⊆ {x | ε ≤ ‖x - p‖ ∧ ‖x - p‖ ≤ 3 / 2 * ε'} := by
    refine closure_minimal (fun x hx => ?_) ((isClosed_le continuous_const hc).inter
      (isClosed_le hc continuous_const))
    by_contra h
    refine hx ?_
    simp only [ψ,φ]
    rcases lt_or_ge ‖x - p‖ ε with h1 | h1
    · rw [cap_one hε h1.le,cap_one hε0 (h1.le.trans hε')]
      ring
    · have h2 : 3 / 2 * ε' < ‖x - p‖ := not_le.mp fun h3 => h ⟨h1,h3⟩
      rw [cap_zero hε (by linarith),cap_zero hε0 h2.le]
      ring
  have hball : tsupport ψ ⊆ ball 0 L := fun x hx => by
    rw [mem_ball_zero_iff]
    have h1 := (hs hx).2
    have h2 := norm_le_norm_sub_add x p
    linarith
  refine ⟨ψ,hφ.comp (contDiff_id.sub contDiff_const),
    .of_support_subset_isCompact (isCompact_closedBall 0 L) fun x hx =>
      ball_subset_closedBall (hball (subset_closure hx)),hball,hs,?_⟩
  funext x
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,well]
  rw [laplacian_translate,Tensor.laplacian_add_mul (contDiff_cap ε) (contDiff_cap ε')]
  ring

theorem Context.well_change (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hW : Located i p W)
    (hε : 0 < ε) (hε' : ε ≤ ε') (hL : ‖u‖ + 2 * ε' < L)
    (hd : ∀ k, p k = u ∨ 3 / 2 * ε' < ‖p k - u‖) :
    Tendsto (fun R => test i j ν f W L R (fun x => well ε (x - u)) -
      test i j ν f W L R (fun x => well ε' (x - u))) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hc,hs,ha,he⟩ := well_difference u hε hε' hL
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith [norm_nonneg u]
    exact_mod_cast this
  have ht := (H.null_test hf hW hφ hc hL1 hs (fun k hk => by
    obtain ⟨h1,h2⟩ := ha hk
    rcases hd k with h3 | h3
    · rw [h3,sub_self,norm_zero] at h1
      linarith
    · linarith)).const_mul (-(4 * Real.pi)⁻¹)
  rw [mul_zero] at ht
  refine ht.congr fun R => ?_
  rw [← map_sub,he,map_smul,smul_eq_mul]

theorem test_box (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (f : Fin N → ℝ) (W : ℕ → List (Label N)) {R L' : ℕ} (hR : 1 ≤ R)
    (hs : tsupport φ ⊆ ball 0 L) (hs' : tsupport φ ⊆ ball 0 L') :
    test i j ν f W L R φ = test i j ν f W L' R φ := by
  rw [test_eq,test_eq,sample_box hR hs hs']

theorem Context.split (H : Context i j β ν)
    (hf : ∑ a ∈ Finset.univ.erase i, f a ^ 2 ≤ 1) (hW : Located i p W)
    (hδ : 0 < δ) (hε : 0 < ε) (hM : 0 < M) (hL : 3 / 2 * M < L)
    (hc : ∀ k, closedBall (p k) (3 / 2 * ε) ⊆ closedBall 0 M)
    (hd : ∀ k l, k ≠ l → Disjoint (closedBall (p k) (3 / 2 * ε)) (closedBall (p l) (3 / 2 * ε)))
    (u : Space) :
    Tendsto (fun R => test i j ν f W L R (fun x => Chain.collar δ (x-u)) +
      test i j ν f W L R (far δ M u) -
        ∑ k, (source δ (p k-u) * test i j ν f W L R (fun x => well ε (x - p k)) +
          test i j ν f W L R (remnant δ ε u (p k)))) atTop (𝓝 0) := by
  obtain ⟨h1,h2⟩ := split_region (δ := δ) (u := u) hε hM hc hd
  have hL1 : 1 ≤ L := by
    have : (0:ℝ) < L := by linarith
    exact_mod_cast this
  have ht := (H.null_test hf hW (contDiff_split (ε := ε) (M := M) (u := u) (c := p) hδ)
    (.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 2 * M)) ((subset_tsupport _).trans h1))
      hL1 (h1.trans (closedBall_subset_ball hL)) fun k hk => by
        have h3 : ε ≤ ‖p k - p k‖ := h2 k hk
        rw [sub_self,norm_zero] at h3
        exact hε.not_ge h3).const_mul (-(4 * Real.pi)⁻¹)
  have he : (fun x => Chain.collar δ (x-u)) + far δ M u =
      (-(4 * Real.pi)⁻¹) • laplacian (Chain.split δ ε M u p) +
      ∑ k, (source δ (p k-u) • (fun x => well ε (x - p k)) + remnant δ ε u (p k)) := by
    funext x
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact collar_split hδ x
  rw [mul_zero] at ht
  refine ht.congr fun R => ?_
  rw [← map_add,he]
  simp only [map_add,map_sum,map_smul,smul_eq_mul,add_sub_cancel_right]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
