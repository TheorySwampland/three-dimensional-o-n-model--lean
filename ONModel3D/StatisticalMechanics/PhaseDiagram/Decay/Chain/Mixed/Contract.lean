module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Mirror

/-! Vanishing of the local contraction error in any word away from the slab.
Here the target has unit direction. Magnetic targets in the interior of the unit ball
will follow by linearity. -/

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
  {L R : ℕ} {p : Space} {ε : ℝ} {f g : Fin N → ℝ} {a : Fin 3}
  {W : ℕ → List (Label N)}

/-- Words lying outside the slab about the contracting label. -/
def Outside (i : Fin N) (p : Space) (a : Fin 3) (ε : ℝ) (W : ℕ → List (Label N)) : Prop :=
  ∃ (κ Λ : ℝ) (n : ℕ), 0 < κ ∧ ∀ᶠ R in atTop, (W R).length ≤ n ∧ Table i κ Λ R (W R) ∧
    ∀ d ∈ W R, 4 * ε * R ≤ |(d.site a : ℝ) - p a * R|

theorem patch_slab (hε : 0 < ε) (hp : ‖p‖ + 41 * ε < L) (hR : 1 ≤ R)
    (hd : 2 / (R:ℝ) ≤ ε / 2) {Λ : ℝ} (hΛ : L ≤ Λ) (a b : Fin 3) :
    (∀ x ∈ patch L ε p R, ‖x‖ ≤ Λ * R ∧ |(x a : ℝ) - p a * R| ≤ 2 * ε * R) ∧
    |(between b p (slide p b (33 * ε)) R : ℝ)| ≤ 2 * Λ * R ∧
    ∀ x ∈ patch L ε p R, 2 * x b ≤ between b p (slide p b (33 * ε)) R := by
  let q := slide p b (33 * ε)
  have hs : ‖p - q‖ = 33 * ε := slide_norm _ _ (by positivity)
  have hq : ‖q‖ + 2 * ε < L := by
    have h := norm_le_norm_add_norm_sub' q p
    rw [norm_sub_rev,hs] at h
    linarith
  have hr : (0:ℝ) < R := by exact_mod_cast hR
  refine ⟨fun x hx => ?_,?_,fun x hx => ?_⟩
  · have h := patch_near hε hR hd hx
    exact ⟨site_norm hR (by linarith [norm_le_norm_sub_add (point R x) p]),
      (site_coord hR h a).trans (mul_le_mul_of_nonneg_right (by linarith) hr.le)⟩
  · have h1 : ‖corner R p‖ ≤ Λ * R := site_norm hR
      (by linarith [Tensor.norm_corner_le hR p,norm_le_norm_sub_add (point R (corner R p)) p])
    have h2 : ‖corner R q‖ ≤ Λ * R := site_norm hR
      (by linarith [Tensor.norm_corner_le hR q,norm_le_norm_sub_add (point R (corner R q)) q])
    rw [between,Int.cast_add]
    exact (abs_add_le _ _).trans (by
      change |(corner R p b : ℝ)| + |(corner R q b : ℝ)| ≤ _
      linarith [coord_le (corner R p) b,coord_le (corner R q) b])
  · have ht := (abs_le.mp (site_coord hR (patch_near hε hR hd hx) b)).2
    have h1 := (abs_le.mp (corner_coord hR p b)).1
    have h2 := (abs_le.mp (corner_coord hR (slide p b (33 * ε)) b)).1
    rw [slide_self] at h2
    rw [div_le_iff₀ hr] at hd
    have h3 : (2:ℝ) * x b ≤ (between b p (slide p b (33 * ε)) R : ℝ) := by
      rw [between,Int.cast_add]
      linarith
    exact_mod_cast h3

theorem Context.contract_unit (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1) (b : Bool)
    (hε : 0 < ε) (hp : ‖p‖ + 41 * ε < L) (hW : Outside i p a ε W) :
    Tendsto (fun R => defect i j ν R b f g (shell L ε p R) (corner R p) (W R)) atTop (𝓝 0) := by
  obtain ⟨κ,Λ,n,hκ,hw⟩ := hW
  obtain ⟨C,hC,h1⟩ := H.local_residual hf hg b hε (by linarith : ‖p‖ + 2 * ε < L)
  obtain ⟨m,hm⟩ : ∃ m : Fin 3, m ≠ a := exists_ne a
  refine Metric.tendsto_nhds.mpr fun η hη => ?_
  have hL : L ≤ max Λ (L:ℝ) := le_max_right _ _
  obtain ⟨ζ,hζ,h2⟩ := H.slab (max n 2) (show 0 < min κ (ε/8) by positivity)
    ((min_le_right _ _).trans (show ε / 8 ≤ 2 * ε by linarith))
    ((Nat.cast_nonneg L).trans hL) hC (half_pos hη)
  filter_upwards [h1,hw,h2,half_small hε,(H.mirror_small hf hg b hε hp m).eventually_le_const hζ]
    with R h3 h4 h5 hR h6
  have h7 := patch_slab hε hp hR.1 hR.2 hL a m
  rw [Real.dist_eq,sub_zero,← residual_integral]
  refine (h5 (patch L ε p R) _ (W R) a m (p a) _ hm.symm
    ((Tensor.abs_apply_le p a).trans (by linarith)) h7.1
    (h3.mono (fun _ h => ?_) le_rfl) (h4.1.trans (le_max_left _ _))
    (h4.2.1.mono (min_le_left _ _) (le_max_left _ _)) (fun d hd => ?_) h7.2.1 h7.2.2 h6).trans_lt
      (half_lt_self hη)
  · exact ⟨h.1.trans (le_max_right _ _),h.2.1.mono (min_le_right _ _) hL,h.2.2⟩
  · convert h4.2.2 d hd using 1
    ring


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
