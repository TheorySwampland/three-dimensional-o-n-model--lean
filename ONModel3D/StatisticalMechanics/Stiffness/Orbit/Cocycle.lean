module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Mean
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Control

/-! The conditional weight of a balanced turn is multiplicative along the orbits,
conditional means are carried by the group, and the path of weights has exactly
the invariance of an orbit law, continuity/orbit-score.md, section 3, (7) and (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

variable {Ω : Type*} {m : MeasurableSpace Ω} [TopologicalSpace Ω] [CompactSpace Ω]
  [mΩ : MeasurableSpace Ω] [BorelSpace Ω] [StandardBorelSpace Ω] {ν : Measure Ω}
  [IsProbabilityMeasure ν] {T : Turn Ω} {E F G D X : Ω → ℝ}


omit [CompactSpace Ω] [BorelSpace Ω] in
/-- Pairing of a function of `m` after a turn with the squared weight. -/
theorem IsBalanced.integral_sq (h : IsBalanced m ν T E fun _ => 1) (t : ℝ) (hF : Measurable[m] F)
    (hb : ∃ c, ∀ σ, |F σ| ≤ c) :
    ∫ ω, F (T.move t ω) * ctilt m ν T E (fun _ => 1) t ω ^ 2 ∂ν = ∫ ω, F ω ∂ν := by
  simpa only [sq, mul_one] using h t F hF hb

omit [TopologicalSpace Ω] [CompactSpace Ω] mΩ [BorelSpace Ω] [StandardBorelSpace Ω] in
theorem bounded_mul (hF : ∃ c, ∀ σ, |F σ| ≤ c) (hG : ∃ c, ∀ σ, |G σ| ≤ c) :
    ∃ c, ∀ σ, |F σ * G σ| ≤ c := by
  obtain ⟨c, hc⟩ := hF
  obtain ⟨d, hd⟩ := hG
  exact ⟨c * d, fun σ => by
    rw [abs_mul]
    exact mul_le_mul (hc σ) (hd σ) (abs_nonneg _) ((abs_nonneg _).trans (hc σ))⟩

omit [BorelSpace Ω] in
theorem bounded_ctilt (hF : Continuous F) (hE : Continuous E) (t : ℝ) :
    ∃ c, ∀ ω, |ctilt m ν T E F t ω| ≤ c := by
  obtain ⟨c, -, hc⟩ := exists_bound_ctilt (m := m) (ν := ν) (T := T) hF hE t
  exact ⟨c, hc⟩

/-- The conditional mean of a balanced observable is carried along the orbits. -/
theorem IsBalanced.transport (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t))
    (hE : Continuous E) (h : IsBalanced m ν T E fun _ => 1) (hD : IsBalanced m ν T E D)
    (hDc : Continuous D) (t : ℝ) : ∀ᵐ ω ∂ν,
      ctilt m ν T E D t ω * ctilt m ν T E (fun _ => 1) t ω =
        cond m ν D (T.move t ω) * ctilt m ν T E (fun _ => 1) t ω ^ 2 := by
  have hq := measurable_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1) continuous_const hE t
  have hqb := bounded_ctilt (m := m) (ν := ν) (T := T) (F := fun _ => 1) continuous_const hE t
  have hc : Measurable[m] (cond m ν D) := measurable_cond hDc
  obtain ⟨c, h0, hcb⟩ := exists_bound hDc
  refine ae_eq_of_pairing hm ((measurable_ctilt hDc hE t).mul hq)
    ((hc.comp (hT t)).mul (hq.pow_const 2)) (bounded_mul (bounded_ctilt hDc hE t) hqb) ?_ fun A hA hAb => ?_
  · simp only [sq]
    exact bounded_mul ⟨c, fun σ => abs_cond_le hcb _⟩ (bounded_mul hqb hqb)
  · obtain ⟨d, hd⟩ := hAb
    let B (ω : Ω) := A (T.move (-t) ω)
    have hB : Measurable[m] B := hA.comp (hT (-t))
    have hBb : ∃ c, ∀ σ, |B σ| ≤ c := ⟨d, fun σ => hd _⟩
    have hAB (ω : Ω) : B (T.move t ω) = A ω := congrArg A (T.move_neg t ω)
    have h1 := hD t B hB hBb
    have h2 := h.integral_sq t (hB.mul hc) (bounded_mul hBb ⟨c, abs_cond_le hcb⟩)
    simp only [Pi.mul_apply, hAB] at h1 h2
    rw [h1, ← integral_mul_cond hm hB hBb hDc, ← h2]
    exact integral_congr_ae (ae_of_all _ fun ω => mul_assoc _ _ _)

/-- The conditional weight is a cocycle. -/
theorem IsBalanced.cocycle (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t))
    (hE : Continuous E) (h : IsBalanced m ν T E fun _ => 1) (s t : ℝ) : ∀ᵐ ω ∂ν,
      ctilt m ν T E (fun _ => 1) (s + t) ω =
        ctilt m ν T E (fun _ => 1) s ω * ctilt m ν T E (fun _ => 1) t (T.move s ω) := by
  let q (t : ℝ) := ctilt m ν T E (fun _ => 1) t
  have hq (t : ℝ) : Measurable[m] (q t) := measurable_ctilt continuous_const hE t
  have hqb (t : ℝ) : ∃ c, ∀ σ, |q t σ| ≤ c := bounded_ctilt continuous_const hE t
  have hq0 (t : ℝ) (ω : Ω) : 0 < q t ω := T.tilt_pos hE t
  have key : (fun ω => q (s + t) ω * q (s + t) ω) =ᵐ[ν]
      fun ω => (q t (T.move s ω) * q t (T.move s ω)) * (q s ω * q s ω) := by
    have hb' : ∃ c, ∀ σ, |q t (T.move s σ)| ≤ c := (hqb t).imp fun c hc σ => hc _
    refine ae_eq_of_pairing hm ((hq _).mul (hq _))
      ((((hq t).comp (hT s)).mul ((hq t).comp (hT s))).mul ((hq s).mul (hq s)))
      (bounded_mul (hqb _) (hqb _)) (bounded_mul (bounded_mul hb' hb')
        (bounded_mul (hqb _) (hqb _))) fun A hA ⟨d, hd⟩ => ?_
    let B (ω : Ω) := A (T.move (-(s + t)) ω)
    have hB : Measurable[m] B := hA.comp (hT _)
    have hBb : ∃ c, ∀ σ, |B σ| ≤ c := ⟨d, fun σ => hd _⟩
    have hAB (ω : Ω) : B (T.move (s + t) ω) = A ω := congrArg A (T.move_neg _ ω)
    have hAB' (ω : Ω) : B (T.move t (T.move s ω)) = A ω := by rw [← T.move_add]; exact hAB ω
    have h1 := h.integral_sq (s + t) hB hBb
    have h2 := h.integral_sq t hB hBb
    have h3 := h.integral_sq s ((hB.comp (hT t)).mul ((hq t).pow_const 2))
      (by simp only [sq]; exact bounded_mul (hBb.imp fun c hc σ => hc _) (bounded_mul (hqb _) (hqb _)))
    simp only [Pi.mul_apply, Function.comp_apply, hAB, hAB'] at h1 h3
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (h1.trans (h2.symm.trans
      (h3.symm.trans (integral_congr_ae (ae_of_all _ fun ω => ?_)))))
    · simp only [q, sq]
    · simp only [q, sq]
      ring
  filter_upwards [key] with ω hω
  have h1 := hq0 (s + t) ω
  have h2 := mul_pos (hq0 s ω) (hq0 t (T.move s ω))
  have h3 : q (s + t) ω ^ 2 = (q s ω * q t (T.move s ω)) ^ 2 := by
    rw [sq, hω]
    ring
  exact (pow_left_inj₀ h1.le h2.le two_ne_zero).mp h3

variable (m ν) in
/-- The path of conditional weights. -/
def weightPath (hE : T.HasSlope E X) (ω : Ω) : Path :=
  ⟨fun t => ctilt m ν T E (fun _ => 1) t ω, Turn.continuous_tilt (T.hasSlope_const 1) hE⟩

theorem measurable_weightPath (hm : m ≤ mΩ) (hE : T.HasSlope E X) :
    Measurable (weightPath m ν hE) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (measurable_ctilt continuous_const hE.base t).mono hm le_rfl

/-- Exact invariance of the path of weights at a fixed scale. -/
theorem IsBalanced.invariant (hm : m ≤ mΩ) (hT : ∀ t, Measurable[m, m] (T.move t))
    (hE : T.HasSlope E X) (h : IsBalanced m ν T E fun _ => 1) (s : ℝ) (Ψ : Path →ᵇ ℝ) :
    ∫ ω, weightPath m ν hE ω s ^ 2 * Ψ (rebase s (weightPath m ν hE ω)) ∂ν =
      ∫ ω, Ψ (weightPath m ν hE ω) ∂ν := by
  have hmeas : Measurable[m] (weightPath m ν hE) := by
    refine @Measurable.of_comap_le _ _ m _ _ ?_
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun t => ?_
    rw [MeasurableSpace.comap_comp]
    exact (measurable_ctilt continuous_const hE.base t).comap_le
  have h1 := h.integral_sq s (Ψ.continuous.measurable.comp hmeas)
    ⟨‖Ψ‖, fun σ => Ψ.norm_coe_le_norm _⟩
  refine Eq.trans (integral_congr_ae ?_) h1
  obtain ⟨S, hS, hd⟩ := TopologicalSpace.exists_countable_dense ℝ
  filter_upwards [(ae_ball_iff hS).mpr fun t _ => h.cocycle hm hT hE.base s t] with ω hω
  have h2 : rebase s (weightPath m ν hE ω) = weightPath m ν hE (T.move s ω) := by
    refine DFunLike.coe_injective (Continuous.ext_on hd (map_continuous _) (map_continuous _)
      fun t ht => ?_)
    change ctilt m ν T E (fun _ => 1) (s + t) ω / ctilt m ν T E (fun _ => 1) s ω =
      ctilt m ν T E (fun _ => 1) t (T.move s ω)
    rw [hω t ht, mul_div_cancel_left₀ _ (ctilt_one_pos hE.base s ω).ne']
  rw [h2, mul_comm]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
