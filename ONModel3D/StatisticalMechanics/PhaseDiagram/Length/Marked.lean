module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Constraint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Maximum
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Curvature
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Expansion
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The three site weights from continuity/sphere.md (1).
The variational value takes the logarithm for each state separately.
A constant offset keeps the quadratic penalty inside the supremum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Length

open Set

variable {S Ω : Type*} [MeasurableSpace S] (μ : Ω → Measure S) (X : Ω → ℝ) (Y : S → ℝ)

def moment (V : ℝ → ℝ) (q : Ω) : ℝ := ∫ z, V (Y z) ∂μ q

def markedValue (δ a : ℝ) (c : Fin 3 → ℝ) (V : Fin 3 → ℝ → ℝ) (x : ℝ) (q : Ω) : ℝ :=
  x * X q + δ * moment μ Y id q +
    ∑ j, c j * logTilt (μ q) (fun z => V j (Y z)) - a

def MarkedConcavity : Prop :=
  ∀ (δ a : ℝ) (c : Fin 3 → ℝ) (V : Fin 3 → ℝ → ℝ), (∀ j, 0 ≤ c j) →
    (∀ j, Continuous (V j)) → (∀ j, ConcaveOn ℝ (Icc (-1) 1) (V j)) →
    ConcaveOn ℝ (Ioi 0) (fun t => sSup (range (markedValue μ X Y δ a c V (Real.sqrt t))))

variable {μ X Y}

theorem MarkedConcavity.expansion (hm : MarkedConcavity μ X Y)
    (F : Polynomial ℝ) (b : ℝ) {C ε : ℝ} (hε : 0 < ε)
    (hc : ConcaveOn ℝ (Icc (-1) 1) (fun t => ε * (F.eval t - C * t^2))) :
    ConcaveOn ℝ (Ioi 0) (fun t => sSup (range fun q =>
      Real.sqrt t * X q + expanded (μ q) (fun z => F.eval (Y z)) Y b C ε)) := by
  let c : Fin 3 → ℝ := ![1/ε, 1/(2*ε), 1/(2*ε)]
  let V : Fin 3 → ℝ → ℝ := ![fun y => ε * (F.eval y - C*y^2),
    fun y => Real.sqrt (2*C*ε) * y, fun y => -Real.sqrt (2*C*ε) * y]
  have hs (j) : 0 ≤ c j := by fin_cases j <;> simp [c] <;> positivity
  have hv (j) : Continuous (V j) := by
    fin_cases j
    · exact (F.continuous.sub ((continuous_id'.pow 2).const_mul C)).const_mul ε
    · exact continuous_id'.const_mul _
    · exact continuous_id'.const_mul _
  have hk (j) : ConcaveOn ℝ (Icc (-1) 1) (V j) := by
    fin_cases j
    · exact hc
    · exact concaveOn_linear _
    · exact concaveOn_linear _
  have he (t : ℝ) : markedValue μ X Y (2*C*b) (C*b^2) c V t =
      fun q => t * X q + expanded (μ q) (fun z => F.eval (Y z)) Y b C ε := by
    funext q
    simp [markedValue, Fin.sum_univ_three, c, V, expanded, moment]
    ring
  convert hm (2*C*b) (C*b^2) c V hs hv hk using 1
  funext t
  exact congrArg (fun f : Ω → ℝ => sSup (range f)) (he _).symm

variable [TopologicalSpace Ω] [CompactSpace Ω] [∀ q, IsProbabilityMeasure (μ q)]

theorem MarkedConcavity.constrained_sqrt (hm : MarkedConcavity μ X Y)
    (F : Polynomial ℝ) {b : ℝ} (hy : Measurable Y) (hy₁ : ∀ z, |Y z| ≤ 1)
    (hX : Continuous X) (hY : Continuous (moment μ Y id))
    (hF : Continuous (moment μ Y (fun t => F.eval t))) (hb : ∃ q, moment μ Y id q = b) :
    ConcaveOn ℝ (Ioi 0) (fun t => constrained X (moment μ Y id)
      (moment μ Y (fun z => F.eval z)) b (Real.sqrt t)) := by
  let _ : Nonempty Ω := ⟨hb.choose⟩
  refine concaveOn_constrained_sqrt hX hY hF hb ?_
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_concaveOn_mul_sub_sq F] with C hC hc
  let G := fun t : ℝ => F.eval t - C*t^2
  have hG : Continuous G := F.continuous.sub ((continuous_id'.pow 2).const_mul C)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  let H (ε t : ℝ) (q : Ω) :=
    Real.sqrt t * X q + expanded (μ q) (fun z => F.eval (Y z)) Y b C ε
  refine concaveOn_sSup_range (l := 𝓝[>] 0) (F := H) ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hm.expansion F b hε (hc ε hε.le)
  · intro t _
    exact (isCompact_range (((hX.const_mul (Real.sqrt t)).add hF).sub
      (((hY.sub continuous_const).pow 2).const_mul C))).bddAbove
  · intro t _
    let d (ε : ℝ) := ε * M^2 + 2 * C * Real.sqrt (2 * C * ε)
    have hd : Continuous d :=
      (continuous_id'.mul_const _).add ((continuous_id'.const_mul _).sqrt.const_mul _)
    refine ⟨d,by simpa [d] using hd.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto,?_⟩
    have hl : Tendsto (fun ε : ℝ => ε * M) (𝓝[>] 0) (𝓝 0) := by
      simpa using (continuous_id'.mul_const M).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin,hl.eventually (gt_mem_nhds (by norm_num :
      (0:ℝ) < 1/4))] with ε (hε : 0 < ε) hεM q
    dsimp only [H]
    rw [add_sub_assoc _ _ (C * _ ^ 2),add_sub_add_left_eq_sub]
    exact abs_expanded_sub_le (μ q) (F.continuous.measurable.comp hy) hy
      (fun z => (Real.norm_eq_abs _).symm.le.trans (hM _ (abs_le.mp (hy₁ z)))) hy₁
      hC hε hεM.le b

end Length

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
