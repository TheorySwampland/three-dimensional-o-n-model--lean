module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Constant.Size

/-! Words of separated labels are bounded, item 1 of the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Filter MeasureTheory

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem bounded (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hr : Regular i j ν)
    (hf : IsFree i j ν) : Bounded i j ν := by
  intro n δ L C hδ
  choose K hK h1 using fun m : ℕ => size h hij hf hr (by norm_num : (1:ℝ) < 5/4) m
  have h2 (m : ℕ) := h1 m (fun _ => δ) fun _ => hδ
  obtain ⟨R₀,hR₀⟩ := eventually_atTop.mp ((Finset.range (n+1)).eventually_all.mpr fun m _ => h2 m)
  let c := max C 1 * max (rate (5/4) true δ) (rate (5/4) false δ)
  have hc (b : Bool) : rate (5/4) b δ ≤ max (rate (5/4) true δ) (rate (5/4) false δ) := by
    cases b
    · exact le_max_right _ _
    · exact le_max_left _ _
  have hp (b : Bool) := rate_pos (5/4) b hδ
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) ((hp true).le.trans (le_max_left _ _))
  refine ⟨∑ m ∈ Finset.range (n+1), K m * c ^ m,R₀,fun R hR W hW hs => ?_⟩
  have hm : W.length ∈ Finset.range (n+1) := Finset.mem_range.mpr (by omega)
  have h3 := hR₀ R hR _ hm (fun k => W.get k) fun k l hkl x hx y hy => by
    have hw := List.pairwise_iff_get.mp hs.apart
    rcases lt_or_gt_of_ne hkl with h4 | h4
    · exact hw k l h4 x hx y hy
    · rw [dist_comm]
      exact hw l k h4 y hy x hx
  rw [List.ofFn_get] at h3
  refine h3.trans (le_trans ?_ (Finset.single_le_sum (f := fun m => K m * c ^ m)
    (fun m _ => mul_nonneg (hK m).le (pow_nonneg hc0 m)) hm))
  refine mul_le_mul_of_nonneg_left ?_ (hK _).le
  refine (Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Atom.weight_nonneg _) (hp _).le) fun k _ =>
    (?_ : _ ≤ c)).trans_eq (by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin])
  exact mul_le_mul (((hs.bounded _ (List.get_mem _ _)).1).trans (le_max_left _ _)) (hc _) (hp _).le
    (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
