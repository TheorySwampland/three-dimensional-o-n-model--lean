module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Supremum
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Integral

/-! The buffered entropy supremum bounds each admissible pair, including
the conditional laws of an interior window, os/vector/surface.md, lines
3–10 and 98–120. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter MeasureTheory Surface

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem continuous_entropy_pair (N : ℕ+) (β : ℝ) (B : Finset Site) :
    Continuous (fun p : ProbabilityMeasure (SpinConfiguration N) ×
      ProbabilityMeasure (SpinConfiguration N) => Lateral.entropy β B p.1 p.2) := by
  let P := ProbabilityMeasure (SpinConfiguration N)
  have hl {f : P × P → P} (hf : Continuous f) :
      Continuous (fun z : (P × P) × SpinConfiguration N =>
        Real.log (windowDensity N B (β,f z.1) (read B z.2))) :=
    (((windowDensity N B).continuous.comp
      (continuous_const.prodMk (hf.comp continuous_fst))).eval
        ((continuous_read B).comp continuous_snd)).log (fun _ => (windowDensity_pos _ _ _).ne')
  let G : C((P × P) × SpinConfiguration N,ℝ) :=
    ⟨_, (hl continuous_fst).sub (hl continuous_snd)⟩
  exact continuous_iff_continuousAt.mpr fun p =>
    tendsto_integral_joint tendsto_id (continuous_fst.tendsto p) G

theorem entropy_le_worst {L w : ℕ} (hμ : InRegion β (box (L+w)) μ)
    (hν : InRegion β (box (L+w)) ν) :
    Lateral.entropy β (box L) μ ν ≤ worst N β L w := by
  refine le_csSup ?_ ⟨μ, ν, hμ, hν, rfl⟩
  refine (isCompact_range (continuous_entropy_pair N β (box L))).bddAbove.mono ?_
  rintro _ ⟨ρ, τ, _, _, rfl⟩
  exact ⟨(ρ,τ), rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
