module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Trace

/-!
# Comparison on a half ball with isolated punctures

A positive superlevel is closed when the function is nonpositive in
punctured neighborhoods of the exceptional points. Its maximum must be
in the interior, where the strictly positive coordinate trace excludes it.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free

open Filter Tier
open scoped Topology InnerProductSpace

open Metric

variable {f g : Space → ℝ} {x y : Space} {a b : ℝ} {i : Fin 3}
variable {S : Finset Space} {R : ℝ}

theorem closed_positive (hf : ∀ z ∉ S, ContinuousAt f z)
    (hs : ∀ z ∈ S, ∀ᶠ t in 𝓝[≠] z, f t ≤ 0) (ha : 0 < a) :
    IsClosed {t | t ∉ S ∧ a ≤ f t} := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z ∈ S
  · filter_upwards [eventually_nhdsWithin_iff.mp (hs z h)] with t ht
    intro he
    have hn : t ≠ z := fun eq => he.1 (eq.symm ▸ h)
    exact ha.not_ge (he.2.trans (ht hn))
  have hz' : f z < a := lt_of_not_ge fun he => hz ⟨h,he⟩
  filter_upwards [(hf z h).eventually (gt_mem_nhds hz')] with t ht
  exact fun he => (not_le.mpr ht) he.2

theorem maximum (hf : ∀ z ∉ S, ContinuousAt f z)
    (hs : ∀ z ∈ S, ∀ᶠ t in 𝓝[≠] z, f t ≤ 0)
    (hp : ∀ z ∉ S, z i = y i → f z ≤ 0)
    (hb : ∀ z ∉ S, y i ≤ z i → dist z y = R → f z ≤ 0)
    (hd : ∀ z ∉ S, y i < z i → dist z y < R → ∃ a, 0 < a ∧ TraceAt f z a)
    (hx : x ∉ S) (hxi : y i ≤ x i) (hxr : dist x y ≤ R) : f x ≤ 0 := by
  by_contra! hpos
  let K := closedBall y R ∩ {t : Space | y i ≤ t i} ∩ {t | t ∉ S ∧ f x ≤ f t}
  have hk : IsCompact K := ((isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (by fun_prop))).inter_right (closed_positive hf hs hpos)
  have hxk : x ∈ K := ⟨⟨mem_closedBall.mpr hxr,hxi⟩,hx,le_rfl⟩
  obtain ⟨z,hz,hm⟩ := hk.exists_isMaxOn ⟨x,hxk⟩
    (show ContinuousOn f K from fun z hz => (hf z hz.2.1).continuousWithinAt)
  have hz0 := hpos.trans_le (hm hxk)
  have hzS : z ∉ S := hz.2.1
  have hzi : y i < z i := lt_of_le_of_ne hz.1.2 fun e => hz0.not_ge (hp z hzS e.symm)
  have hzr : dist z y < R := lt_of_le_of_ne (mem_closedBall.mp hz.1.1)
    fun e => hz0.not_ge (hb z hzS hzi.le e)
  have hloc : IsLocalMax f z := by
    have hi : ∀ᶠ t : Space in 𝓝 z, y i < t i :=
      (show Continuous (fun t : Space => t i) by fun_prop).continuousAt.eventually (lt_mem_nhds hzi)
    filter_upwards [hi,ball_mem_nhds z (show 0 < R - dist z y from sub_pos.mpr hzr),
      S.finite_toSet.isClosed.isOpen_compl.mem_nhds hzS] with t ht htr hts
    have td := (mem_ball.mp htr)
    rcases le_total (f x) (f t) with hf'|hf'
    · exact hm (show t ∈ K from ⟨⟨mem_closedBall.mpr
        ((dist_triangle t z y).trans (le_sub_iff_add_le.mp td.le)),ht.le⟩,hts,hf'⟩)
    exact hf'.trans (hm hxk)
  obtain ⟨a,ha,htrace⟩ := hd z hzS hzi hzr
  exact ha.not_ge (htrace.nonpos hloc)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free
end
