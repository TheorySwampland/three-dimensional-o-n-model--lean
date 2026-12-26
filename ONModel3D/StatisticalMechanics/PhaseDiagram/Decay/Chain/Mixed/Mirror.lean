module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed.Carry

/-! Vanishing reflected square of the mixed contraction error. The shell at
the image is tested on the entire lattice before passing to the limit. -/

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
  {L R : ℕ} {p q : Space} {ε : ℝ} {f g h : Fin N → ℝ}

theorem Context.outer_bound (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (hh : ∑ c ∈ Finset.univ.erase i, h c ^ 2 ≤ 1) (b : Bool)
    (hε : 0 < ε) (hp : ‖p‖ + 2 * ε < L) (hq : ‖q‖ + 2 * ε < L)
    (hd : 6 * ε < ‖p - q‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ R : ℕ in atTop,
      ∀ x : Site, ε / 2 ≤ ‖point R x - q‖ → ‖point R x - q‖ ≤ 2 * ε →
        |defect i j ν R b f g (shell L ε p R) (corner R p) [leg h x,mate b g q R]| ≤ C := by
  obtain ⟨B,hB,h1⟩ := H.local_residual hf hg b hε hp
  obtain ⟨C,hC,h2⟩ := H.bound 4 (ε / 8) L (by positivity)
  refine ⟨B*C,mul_nonneg (by linarith) hC.le,?_⟩
  filter_upwards [h1,h2,half_small (half_pos hε)] with R h3 h4 hR x hx hx'
  have h5 := (Tensor.norm_corner_le hR.1 q).trans hR.2
  have h6 : Table i (ε/8) L R [leg h x,mate b g q R] := by
    refine ⟨fun d hd => ?_,fun d hd => ?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · exact ⟨hh,by simp [leg]⟩
      · simp only [Label.Good,mate,Pi.neg_apply,neg_sq,hg,le_refl,implies_true,and_self]
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl | rfl
      · exact site_norm hR.1 (x := x) (by linarith [norm_le_norm_sub_add (point R x) q])
      · exact site_norm hR.1 (x := corner R q)
          (by linarith [norm_le_norm_sub_add (point R (corner R q)) q])
    · have h7 : ε / 8 * R ≤ dist x (corner R q) := dist_lower hR.1
        (by linarith [norm_sub_le_norm_sub_add_norm_sub (point R x) (point R (corner R q)) q])
      simpa [leg,mate] using h7
  rw [← residual_integral]
  refine h3.against (continuous_value _) hC.le fun V hV => ?_
  simp only [← value_append]
  refine h4 _ (hV.2.1.append h6 (fun d hd e he => ?_)) ?_
  · have h7 := patch_near hε hR.1 (show 2 / (R:ℝ) ≤ ε / 2 by linarith [hR.2]) (hV.2.2 d hd)
    have h8 : ‖point R e.site - q‖ ≤ 2 * ε := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · exact hx'
      · exact h5.trans (by linarith)
    rw [norm_sub_rev] at h7
    refine dist_lower hR.1 ?_
    linarith [norm_sub_le_norm_sub_add_norm_sub p (point R d.site) q,
      norm_sub_le_norm_sub_add_norm_sub (point R d.site) (point R e.site) q]
  · simp
    exact hV.1

theorem Context.mirror_small (H : Context i j β ν)
    (hf : ∑ c ∈ Finset.univ.erase i, f c ^ 2 ≤ 1)
    (hg : ∑ c ∈ Finset.univ.erase i, g c ^ 2 = 1)
    (b : Bool) (hε : 0 < ε) (hp : ‖p‖ + 41 * ε < L) (a : Fin 3) :
    Tendsto (fun R => echo ν (.axis a) (between a p (slide p a (33 * ε)) R)
      (residual i j ν R b f g (shell L ε p R) (corner R p))) atTop (𝓝 0) := by
  let q := slide p a (33 * ε)
  let θ := fun R => mirrorPerm a (between a p q R)
  have he : IsImage a p q := slide_image _ _ _
  have hs : ‖p - q‖ = 33 * ε := slide_norm _ _ (by positivity)
  have hq : ‖q‖ + 4 * ε < L := by
    have h := norm_le_norm_add_norm_sub' q p
    rw [norm_sub_rev,hs] at h
    linarith
  have hnf : ∑ c ∈ Finset.univ.erase i, (-f) c ^ 2 ≤ 1 := by
    simpa only [Pi.neg_apply,neg_sq] using hf
  let F := fun R x => defect i j ν R b f g (shell L ε p R) (corner R p) [leg (-f) x,mate b g q R]
  have h1 := H.outer_bound hf hg hnf b hε (by linarith : ‖p‖ + 2*ε < L)
    (by linarith : ‖q‖ + 2*ε < L) (by linarith)
  have h2 (y : Space) (hyl : ε / 4 ≤ ‖y - q‖) (hyr : ‖y - q‖ ≤ 3 * ε) :
      Tendsto (fun R => F R (corner R y)) atTop (𝓝 0) := by
    have hs' : q a = p a + 33 * ε := slide_self _ _ _
    have h3 := (Tensor.abs_apply_le (y - q) a).trans hyr
    rw [PiLp.sub_apply,abs_le] at h3
    refine H.test_outer hf hg hnf b hε (by linarith)
      (by linarith [norm_le_norm_sub_add y q]) (by linarith) (a := a)
      (by linarith [h3.1]) (by linarith) ?_ ?_ ?_
    · exact sub_ne_zero.mp (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by positivity) hyl)))
    · have h4 := norm_sub_le_norm_sub_add_norm_sub p y q
      rw [norm_sub_rev p y] at h4
      linarith
    · rw [norm_sub_rev,hs]
      linarith
  have h3 := carried_sum hε (by linarith : ‖p‖ + 2 * ε < L) θ
    (fun _ hR => mirror_carries he hR) F h1 h2
  obtain ⟨D,_,h4⟩ := H.multiplier_bound hf hg b
  have h5 := tendsto_mul_zero (f := fun R => multiplier i j ν R b f g)
    (by simpa only [Real.norm_eq_abs] using h4)
    (H.test_relic hf hg b hε (by linarith : ‖p‖ + 2 * ε < L) a)
  have ht := h3.sub h5
  rw [sub_zero] at ht
  refine ht.congr fun R => ?_
  rw [residual_echo]
  have h6 : (Normal.axis a).mirror (between a p q R) (corner R p) = corner R q := mirror_corner he _
  simp only [q] at h6
  simp only [h6]
  rfl


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Mixed
end
