module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.ColourPair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.DivergenceConvergence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Mark
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Network

/-! Number the copies of every lattice bond, independently conditional on
the two currents. Reading the numbered directions recovers the complete
joint law and the distribution on any finite set of bonds is the limit of
the corresponding numbered box distributions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open Filter MeasureTheory
open scoped Topology ENNReal

variable {β : ℝ} {B : Type}

/-- Conditional law of all the numbered directions given the two counts. -/
def tapeDraw (p : TwoCounts) : Measure (LatticeBond → BondTape) :=
  Measure.infinitePi fun e => (draw (joint p.1 p.2 e)).toMeasure

instance (p : TwoCounts) : IsProbabilityMeasure (tapeDraw p) := by
  unfold tapeDraw
  infer_instance

theorem measurable_tapeDraw : Measurable tapeDraw := by
  refine measurable_marks draw (r := fun p : TwoCounts => joint p.1 p.2) ?_
  intro e
  exact (measurable_pi_apply e).comp (measurable_joint_window (Function.Embedding.refl LatticeBond))

theorem tapeDraw_tally (p : TwoCounts) :
    ∀ᵐ u ∂tapeDraw p, ∀ e, tally (u e) = joint p.1 p.2 e := by
  apply ae_all_iff.mpr
  intro e
  exact (measurePreserving_eval_infinitePi
    (fun i => (draw (joint p.1 p.2 i)).toMeasure) e).quasiMeasurePreserving.ae (draw_tally _)

theorem tapeDraw_readPair (p : TwoCounts) :
    (tapeDraw p).map readPair = Measure.dirac p := by
  have h : readPair =ᵐ[tapeDraw p] fun _ => p := by
    filter_upwards [tapeDraw_tally p] with u hu
    apply Prod.ext
    · funext a
      exact congrFun (hu a.1) (.red,a.2)
    · funext a
      exact congrFun (hu a.1) (.blue,a.2)
  rw [Measure.map_congr h,Measure.map_const,measure_univ,one_smul]

theorem tapeDraw_shift (x : Site) (p : TwoCounts) :
    (tapeDraw p).map (shiftTape x) = tapeDraw (shiftPair x p) := by
  have he (e : LatticeBond) :
      joint (shiftPair x p).1 (shiftPair x p).2 e = joint p.1 p.2 (moveBond x e) := by
    funext i
    rcases i with ⟨c,b⟩
    cases c <;> rfl
  simp only [tapeDraw,he]
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun e => (draw (joint p.1 p.2 e)).toMeasure)
    (moveBond x).injective

def number (μ : ProbabilityMeasure TwoCounts) : ProbabilityMeasure (LatticeBond → BondTape) :=
  ⟨μ.toMeasure.bind tapeDraw,isProbabilityMeasure_bind measurable_tapeDraw.aemeasurable
    (Eventually.of_forall fun _ => inferInstance)⟩

theorem number_readPair (μ : ProbabilityMeasure TwoCounts) :
    MeasurePreserving readPair (number μ).toMeasure μ.toMeasure := by
  refine ⟨measurable_readPair,?_⟩
  change (μ.toMeasure.bind tapeDraw).map readPair = _
  rw [Measure.map_bind measurable_tapeDraw.aemeasurable measurable_readPair.aemeasurable]
  simp only [tapeDraw_readPair,Measure.bind_dirac]

def tapeLaw (hβ : 0 ≤ β) : ProbabilityMeasure (LatticeBond → BondTape) := number (pairLaw hβ)

theorem tapeLaw_readPair (hβ : 0 ≤ β) :
    MeasurePreserving readPair (tapeLaw hβ).toMeasure (pairLaw hβ).toMeasure :=
  number_readPair _

theorem tapeLaw_stationary (hβ : 0 ≤ β) (x : Site) :
    MeasurePreserving (shiftTape x) (tapeLaw hβ).toMeasure (tapeLaw hβ).toMeasure :=
  preserving_bind (pairLaw_stationary hβ x) (measurable_shiftTape x)
    measurable_tapeDraw measurable_tapeDraw (tapeDraw_shift x)

theorem siteFlux_eq_divergence (x : Site) (u : LatticeBond → BondTape) (c : Colour) :
    siteFlux (siteTape x u) c = divergence (readCounts c u) x :=
  siteFlux_eq_of_tally x u c (readCounts c u) (fun _ _ => rfl)

theorem tapeLaw_flux (hβ : 0 ≤ β) :
    ∀ᵐ u ∂(tapeLaw hβ).toMeasure, ∀ x c, siteFlux (siteTape x u) c = 0 := by
  filter_upwards [(tapeLaw_readPair hβ).quasiMeasurePreserving.ae (pairLaw_divergence hβ)]
    with u hu x c
  rw [siteFlux_eq_divergence]
  cases c
  · exact (hu x).1
  · exact (hu x).2

theorem tapeLaw_balanced (hβ : 0 ≤ β) :
    ∀ᵐ u ∂(tapeLaw hβ).toMeasure, ∀ x, Balanced (inbound (siteTape x u)) := by
  filter_upwards [tapeLaw_flux hβ] with u hu x
  exact balanced_of_flux_zero (hu x .red) (hu x .blue)

variable [Fintype B]

theorem number_marginal (μ : ProbabilityMeasure TwoCounts) (j : B ↪ LatticeBond) :
    (number μ).toMeasure.map (fun u => u ∘ j) =
      μ.toMeasure.bind (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure) := by
  change (μ.toMeasure.bind tapeDraw).map (fun u => u ∘ j) = _
  rw [Measure.map_bind measurable_tapeDraw.aemeasurable (measurable_sampleTape j).aemeasurable]
  exact Measure.bind_congr_right (Eventually.of_forall fun p => infinitePi_drawBox _ _)

def tapeVolume (hβ : 0 ≤ β) (Λ : Finset Site) : ProbabilityMeasure (LatticeBond → BondTape) :=
  number ((volume .red hβ Λ).prod (volume .blue hβ Λ))

theorem tapeVolume_marginal (hβ : 0 ≤ β) {Λ : Finset Site} (j : B ↪ LatticeBond)
    (h : ∀ i, j i ∈ incidentBonds Λ) :
    (tapeVolume hβ Λ).toMeasure.map (fun u => u ∘ j) =
      (numberedLaw hβ Λ).toMeasure.map (fun u => u ∘ liftBond j h) := by
  rw [tapeVolume,number_marginal,numberedLaw_marginal]
  rfl

theorem tendsto_tapeLaw (hβ : 0 ≤ β) (j : B ↪ LatticeBond) (s : Set (B → BondTape))
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ((tapeVolume hβ (Ω i)).toMeasure.map (fun u => u ∘ j)).real s) l
      (𝓝 (((tapeLaw hβ).toMeasure.map (fun u => u ∘ j)).real s)) := by
  simp only [tapeVolume,tapeLaw,number_marginal]
  exact tendsto_drawBox_real hβ j s hΩ

theorem tendsto_tapeLaw_integral (hβ : 0 ≤ β) (j : B ↪ LatticeBond)
    {F : (B → BondTape) → ℝ} {C : ℝ} (hF : ∀ u, ‖F u‖ ≤ C)
    {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => ∫ u, F (u ∘ j) ∂(tapeVolume hβ (Ω i)).toMeasure) l
      (𝓝 (∫ u, F (u ∘ j) ∂(tapeLaw hβ).toMeasure)) := by
  have he (μ : ProbabilityMeasure TwoCounts) :
      (∫ u, F (u ∘ j) ∂(number μ).toMeasure) =
      ∫ v, F v ∂μ.toMeasure.bind (fun p => (drawBox (joint p.1 p.2 ∘ j)).toMeasure) := by
    rw [← number_marginal μ j,integral_map (measurable_sampleTape j).aemeasurable
      (measurable_of_countable F).aestronglyMeasurable]
  simp only [tapeVolume,tapeLaw,he]
  exact tendsto_drawBox_integral hβ j hF hΩ

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
