module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Constraint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Curve

/-! The optimizing length in continuity/sphere.md (2). Aligning
the free coordinate while keeping the perturbation fixed forces
equality in its coordinate bound at every positive field. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length

open Set Filter Topology

theorem exists_optimum_curve {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    {X Y F r : Ω → ℝ} {b m : ℝ} (hX : Continuous X) (hY : Continuous Y) (hF : Continuous F)
    (hb : 0 ≤ b) (hm : b ≤ m) (hmx : ∃ ω, Y ω = b ∧ X ω = Real.sqrt (m^2 - b^2))
    (hr : ∀ ω, Y ω = b → r ω ∈ Icc b m)
    (hu : ∀ ω, Y ω = b → X ω ≤ Real.sqrt ((r ω)^2 - b^2))
    (ha : ∀ ω, Y ω = b → ∃ q, Y q = b ∧ X q = Real.sqrt ((r ω)^2 - b^2) ∧ F q = F ω)
    (hs : ConcaveOn ℝ (Ioi 0) (fun t => constrained X Y F b (Real.sqrt t))) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Ioi 0) ∧ Tendsto g atTop (𝓝 m) ∧
      ∀ x, 0 < x → ∃ ω, Y ω = b ∧ x * X ω + F ω = constrained X Y F b x ∧
        X ω = Real.sqrt ((r ω)^2 - b^2) ∧ r ω = g x := by
  obtain ⟨w,hw,hwX⟩ := hmx
  have hopt (x : ℝ) (hx : 0 < x) :
      ∃ ω, Y ω = b ∧ x * X ω + F ω = constrained X Y F b x ∧
        X ω = Real.sqrt ((r ω)^2 - b^2) ∧ X ω = deriv (constrained X Y F b) x := by
    obtain ⟨ω,hω,he⟩ := exists_constrained_eq hX hY hF ⟨w,hw⟩ x
    refine ⟨ω,hω,he,le_antisymm (hu ω hω) ?_,eq_deriv_constrained hX hY hF hs hx hω he⟩
    obtain ⟨q,hq,hqX,hqF⟩ := ha ω hω
    have hle := le_constrained hX hY hF hq x
    rw [hqX,hqF,← he] at hle
    exact le_of_mul_le_mul_left (le_of_add_le_add_right hle) hx
  refine ⟨lengthCurve b (constrained X Y F b),
    continuousOn_lengthCurve b (convexOn_constrained hX hY hF ⟨w,hw⟩) hs,?_,?_⟩
  · obtain ⟨C,hC⟩ := (isCompact_range hF).bddAbove
    refine tendsto_lengthCurve (c := F w) (C := C) hb hm ?_ ?_
    · intro x hx
      obtain ⟨ω,hω,_,ha',hd⟩ := hopt x hx
      obtain ⟨hl,hu'⟩ := hr ω hω
      rw [← hd,ha']
      exact ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt
        (sub_le_sub_right (pow_le_pow_left₀ (hb.trans hl) hu' 2) _)⟩
    · intro x hx
      obtain ⟨ω,_,he,_,hd⟩ := hopt x hx
      rw [← hwX,← hd]
      exact ((le_constrained hX hY hF hw x).trans_eq he.symm).trans
        (add_le_add le_rfl (hC (mem_range_self ω)))
  · intro x hx
    obtain ⟨ω,hω,he,ha',hd⟩ := hopt x hx
    refine ⟨ω,hω,he,ha',?_⟩
    have hl := (hr ω hω).1
    rw [lengthCurve,← hd,ha',Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hb hl 2)),
      add_sub_cancel,Real.sqrt_sq (hb.trans hl)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Length
end
