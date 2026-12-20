module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.SelectionBound

/-! Vanishing fields select the stationary state on a supporting face,
as in continuity/transverse.md, line 18, and continuity/resample.md (3).
Every accumulation point is a Gibbs state with the prescribed coordinate.
Uniqueness on the face then gives convergence of the laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory
open scoped Topology
open QuantumFieldTheory.SpinField.Critical.Activation

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem IsMaximal.tendsto_fieldState_of_coordinate (h : IsMaximal β e μ)
    (hN : 3 ≤ N.val) (hβ : 0 < β) {ι : Type*} {l : Filter ι}
    {T : ι → Type} [∀ m, AddCommGroup (T m)] [∀ m, Fintype (T m)]
    {p : ∀ m, Site →+ T m} {t : ι → ℝ} (hh : Tendsto t l (𝓝 0))
    (hp : ∀ S : Finset Site, ∀ᶠ m in l, Set.InjOn (p m) (S : Set Site))
    (hc : Tendsto (fun m => magnetization (fieldState β (p m) e (t m)) e)
      l (𝓝 (spontaneousMagnetization N β))) :
    Tendsto (fun m => fieldState β (p m) e (t m)) l (𝓝 μ) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  let u := fun m => fieldState β (p m) e (t m)
  have hu : Tendsto u U (𝓝 (U.map u).lim) := (U.map u).le_nhds_lim
  obtain ⟨ht,hg⟩ := gibbs_of_field_tendsto (hh.mono_left hU)
    (fun S => (hp S).filter_mono hU) hu
  have hf : Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) => magnetization ν e) :=
    (EuclideanSpace.proj e).continuous.comp (continuous_magnetization N)
  have he : magnetization (U.map u).lim e = spontaneousMagnetization N β :=
    tendsto_nhds_unique ((hf.tendsto _).comp hu) (hc.mono_left hU)
  rw [h.unique hN hβ (ν := (U.map u).lim) ⟨ht,hg,he⟩]
  exact hu

theorem IsMaximal.tendsto_fieldState (h : IsMaximal β e μ) (hN : 3 ≤ N.val) (hβ : 0 < β) :
    Tendsto (fun m : ℕ => fieldState β (quotient (m^2)) e (1/m)) atTop (𝓝 μ) := by
  have hs : Tendsto (fun m : ℕ => m^2) atTop atTop := tendsto_pow_atTop (by decide)
  exact h.tendsto_fieldState_of_coordinate hN hβ (T := fun m => Cell (m^2))
    (p := fun m => quotient (m^2)) tendsto_one_div_atTop_nhds_zero_nat
    (fun S => hs.eventually (quotient_eventual S)) h.tendsto_field_coordinate

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
