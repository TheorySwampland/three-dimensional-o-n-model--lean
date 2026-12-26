module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Assembly.Record

/-! The joint stop and the response of both bounded columns, work/deficit.md (19), (20c). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Filter MeasureTheory Report

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- One choice of the small exponents works for every kept history and tested family,
with the number of observations chosen last. -/
theorem Finish.uniform (hs : Setting β ν i j) : Finish.Uniform i j ν := by
  obtain ⟨c',hc',η₀,hη₀,κ₀,hκ₀,hi⟩ := Balance.initial hs
  intro c hc
  let δ := min c (min c' (1/10^5))
  have hδ : 0 < δ := lt_min hc (lt_min hc' (by norm_num))
  have hδ₁ : δ ≤ c := min_le_left _ _
  have hδ₂ : δ ≤ c' := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : δ ≤ 1/10^5 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hδ,hδ₁,by linarith,max 1 (10^11/δ),fun A hA =>
    ⟨min κ₀ (δ/10^6),lt_min hκ₀ (by positivity),?_⟩⟩
  intro κ hk hk' b hb γ _
  have hA₁ := (le_max_left _ _).trans hA
  have hA₂ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hA)
  refine ⟨min η₀ (1/10000),lt_min hη₀ (by norm_num),?_⟩
  intro η hη hη' C₀ c₁ C₁ d D _ p₀
  have hη₁ := hη'.trans (min_le_left _ _)
  have hη₂ := hη'.trans (min_le_right _ _)
  obtain ⟨U,_,hZ⟩ := Zero.pinched hs η hη hη₂ C₀
  obtain ⟨C,p,F,a,Z,h₀⟩ := Balance.stages hk (hk'.trans (min_le_right _ _))
    hδ hδ₃ hδ₁ hb hA₁ hA₂ d D U (p₀+10)
  have h₁ := hi κ hk (hk'.trans (min_le_left _ _)) b hb η hη hη₁ C₀ (p₀+10)
  obtain ⟨n₀,hn⟩ := (h₀.and h₁).exists_forall_of_atTop
  refine ⟨n₀,fun n hn' => ⟨1,?_⟩⟩
  intro τ ht ht'
  obtain ⟨⟨H,hl⟩,hstart⟩ := hn n hn'
  exact H.late hl hs hη hη₂ hZ hstart hδ₂ ht ht' γ c₁ C₁

/-- Only the construction of the screened terminal family and its initial high-order
estimate are needed beyond the model assumptions. -/
theorem column (hs : Setting β ν i j) (ht : TerminalStart i j ν) (hc : Cap.Input i j ν) :
    ColumnChange i j ν :=
  Finish.column_change hs ht (Control.screened (by have := hs.lower; omega) hs.ne hc)
    (Finish.uniform hs)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
