module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Path.Forward

/-! One-sided continuous envelopes of the two dual potentials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path

open MeasureTheory LeeYang PhaseDiagram Finset
open Moderate.Coupling (tableSum tableSum_pos complement integral_complement)
open Moderate.Exchange (tableRatio tableGain one_le_tableRatio continuous_tableRatio)
open scoped unitInterval

variable {V E : Type} [Fintype V] [Fintype E] {d : V → ℝ} {u v : E → V} {J s : E → ℝ}
  {f g : (V → ℝ) → ℝ}

open Split Transport
variable {U W : (V → ℝ) → ℝ} {t a k L D : ℝ}

theorem length_triangle (w z y : V → ℝ) : length w y ≤ length w z + length z y := by
  unfold length
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply max_le
  · linarith only [le_max_left (w i - z i) 0,le_max_left (z i - y i) 0]
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

def cap (d : V → ℝ) (f : (V → ℝ) → ℝ) (z : V → ℝ) :=
  sSup ((fun w => f w / 2 - length w z) '' Set.Icc 0 d)

theorem cap_cont (d : V → ℝ) (hf : Continuous f) : Continuous (cap d f) := by
  refine isCompact_Icc.continuous_sSup (f := fun z w => f w / 2 - length w z) ?_
  change Continuous fun p : (V → ℝ) × (V → ℝ) => f p.2 / 2 - length p.2 p.1
  unfold length
  fun_prop

theorem cap_at (h : Box d) (hf : Continuous f) (z : V → ℝ) :
    ∃ w ∈ Set.Icc 0 d, cap d f z = f w / 2 - length w z := by
  apply isCompact_Icc.exists_sSup_image_eq (Set.nonempty_Icc.mpr (fun i => (h.pos i).le))
  unfold length
  exact Continuous.continuousOn (by fun_prop)

theorem cap_le (hf : Continuous f) (z : V → ℝ) {w} (hw : w ∈ Set.Icc 0 d) :
    f w / 2 - length w z ≤ cap d f z := by
  have hc : Continuous fun w => f w / 2 - length w z := by unfold length; fun_prop
  exact le_csSup (isCompact_Icc.image hc).bddAbove (Set.mem_image_of_mem _ hw)

theorem le_cap (hf : Continuous f) {w} (hw : w ∈ Set.Icc 0 d) : f w ≤ 2 * cap d f w := by
  have he := cap_le hf w hw
  simp only [length,sub_self,max_self,sum_const_zero,sub_zero] at he
  linarith only [he]

theorem cap_forward (h : Box d) (hf : Continuous f) : Forward (cap d f) := by
  intro w z
  obtain ⟨y,hy,he⟩ := cap_at h hf w
  linarith only [he,cap_le hf z hy,length_triangle y w z]

theorem pair_cap (h : Box d) (hf : Continuous f) (hg : Continuous g) {T : (V → ℝ) × (V → ℝ) → ℝ}
    (hfg : ∀ w ∈ Set.Icc 0 d, ∀ y ∈ Set.Icc 0 d, f w + g y ≤ T (w,y))
    (z r : V → ℝ) :
    ∃ w ∈ Set.Icc 0 d, ∃ y ∈ Set.Icc 0 d,
    2 * cap d f z + 2 * cap d (fun x => g (d-x)) (d-r) ≤
      T (w,y) - 2 * (length w z + length r y) := by
  obtain ⟨w,hw,ew⟩ := cap_at h hf z
  obtain ⟨x,hx,ex⟩ := cap_at h (f := fun x => g (d-x))
    (hg.comp (continuous_const.sub continuous_id)) (d-r)
  have hy : d-x ∈ Set.Icc 0 d := ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have hs : length x (d-r) = length r (d-x) := by
    unfold length
    apply sum_congr rfl
    intro i _
    rw [Pi.sub_apply,Pi.sub_apply,show x i - (d i - r i) = r i - (d i - x i) by ring]
  refine ⟨w,hw,d-x,hy,?_⟩
  rw [ew,ex,hs]
  linarith only [hfg w hw _ hy]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Path
end
