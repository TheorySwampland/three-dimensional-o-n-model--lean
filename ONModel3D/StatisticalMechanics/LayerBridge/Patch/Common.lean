module

public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Rotate
public import ONModel3D.StatisticalMechanics.LayerBridge.Patch.Transfer

/-! A single uniform phase shared by all sites preserves each direction
of the entropy test, os/vector/patch.md, lines 16 and 56, and bridge.md,
line 95. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch

open MeasureTheory PhaseDiagram

variable {N : ℕ+} {i j : Fin N} {B : Finset Site} {E : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def common (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  ⟨(XY.uniform.prod ν.toMeasure).map (fun p => turn hij p.1 p.2), inferInstance⟩

theorem integral_common (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N))
    (H : C(SpinConfiguration N, ℝ)) :
    (∫ σ, H σ ∂(common hij ν).toMeasure) =
      ∫ a, (∫ σ, H (turn hij a σ) ∂ν.toMeasure) ∂XY.uniform := by
  change (∫ σ, H σ ∂(XY.uniform.prod ν.toMeasure).map (fun p => turn hij p.1 p.2)) = _
  rw [integral_map (continuous_turn hij).aemeasurable H.continuous.aestronglyMeasurable]
  exact integral_prod _ ((H.continuous.comp (continuous_turn hij)).integrable_of_hasCompactSupport
    (.of_compactSpace _))

private theorem integrable_turn (hij : i ≠ j) (ν : ProbabilityMeasure (SpinConfiguration N))
    {H : SpinConfiguration N → ℝ} (hc : Continuous H) :
    Integrable (fun a => ∫ σ, H (turn hij a σ) ∂ν.toMeasure) XY.uniform :=
  ((hc.comp (continuous_turn hij)).integrable_of_hasCompactSupport
    (.of_compactSpace _)).integral_prod_left

private theorem continuous_turn_at (hij : i ≠ j) (a : Circle) : Continuous (turn hij a) := by
  unfold turn
  exact (rotateConfig _).continuous

private theorem TestBound.turned (h : TestBound B μ ν E) (hij : i ≠ j) (a : Circle)
    {H : SpinConfiguration N → ℝ} (hc : Continuous H)
    (hd : ∀ σ τ, (∀ x ∈ B, σ x = τ x) → H σ = H τ) :
    (∫ σ, H (turn hij a σ) ∂μ.toMeasure) -
      Real.log (∫ σ, Real.exp (H (turn hij a σ)) ∂ν.toMeasure) ≤ E :=
  h (fun σ => H (turn hij a σ)) (hc.comp (continuous_turn_at hij a))
    (fun σ τ he => hd (turn hij a σ) (turn hij a τ) fun x hx =>
      turn_site hij a (σ := σ) (τ := τ) (x := x) (he x hx))

theorem TestBound.common_right (h : TestBound B μ ν E) (hij : i ≠ j) (ho : IsIsotropic μ) :
    TestBound B μ (common hij ν) E := by
  intro H hc hd
  have hp := integral_exp_pos (μ := (common hij ν).toMeasure)
    (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
  rw [sub_le_comm, Real.le_log_iff_exp_le hp]
  refine le_trans ?_ (integral_common hij ν ⟨_, hc.rexp⟩).ge
  have ha (a : Circle) : Real.exp ((∫ σ, H σ ∂μ.toMeasure) - E) ≤
      ∫ σ, Real.exp (H (turn hij a σ)) ∂ν.toMeasure := by
    have ht : Continuous (fun σ => H (turn hij a σ)) :=
      hc.comp (continuous_turn_at hij a)
    have ht' := h.turned hij a hc hd
    have htμ := integral_turn hij ho a ⟨H, hc⟩
    simp only [ContinuousMap.coe_mk] at htμ
    rw [← htμ]
    exact (Real.le_log_iff_exp_le (integral_exp_pos
      (ht.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)))).mp (sub_le_comm.mp ht')
  simpa only [ContinuousMap.coe_mk, integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const _) (integrable_turn hij ν hc.rexp) ha

theorem TestBound.common_left (h : TestBound B ν μ E) (hij : i ≠ j) (ho : IsIsotropic μ) :
    TestBound B (common hij ν) μ E := by
  intro H hc hd
  apply sub_le_iff_le_add.mpr
  refine (integral_common hij ν ⟨H, hc⟩).trans_le ?_
  have ha (a : Circle) : (∫ σ, H (turn hij a σ) ∂ν.toMeasure) ≤
      E + Real.log (∫ σ, Real.exp (H σ) ∂μ.toMeasure) := by
    have htμ := integral_turn hij ho a ⟨_, hc.rexp⟩
    simp only [ContinuousMap.coe_mk] at htμ
    rw [← htμ]
    exact sub_le_iff_le_add.mp (h.turned hij a hc hd)
  simpa only [ContinuousMap.coe_mk, integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_turn hij ν hc) (integrable_const _) ha

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Patch
end
