module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyChain
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Martingale.Convergence

/-! Increasing exterior windows with a common interface. Lévy's upward
theorem transfers the local conditional law to the full exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {E Y W : Type*} [mE : MeasurableSpace E] [MeasurableSpace Y] [MeasurableSpace W]

/-- A zero conditional cost gives the resampling identity on every
measurable exterior event, including for unbounded integrable tests. -/
theorem setIntegral_of_localKL_eq_zero {P : Measure (E × Y)} [IsFiniteMeasure P]
    {K : Kernel E Y} [IsMarkovKernel K] (h : localKL P K = 0)
    {s : Set E} (hs : MeasurableSet s) {f : E × Y → ℝ}
    (hf : IntegrableOn f (s ×ˢ Set.univ) P) :
    ∫ p in s ×ˢ Set.univ, f p ∂P = ∫ x in s, ∫ y, f (x,y) ∂K x ∂P.fst := by
  have he := (localKL_eq_zero_iff P K).mp h
  have hi : IntegrableOn f (s ×ˢ Set.univ) (P.fst ⊗ₘ K) := by rwa [← he]
  have hu := Measure.setIntegral_compProd hs MeasurableSet.univ hi
  rw [← he] at hu
  simpa only [Measure.restrict_univ] using hu

variable [Countable Y] [MeasurableSingletonClass Y] [Nonempty Y]

private theorem conditional_atom {V : Type*} [mV : MeasurableSpace V]
    (P : Measure (E × Y)) [IsFiniteMeasure P] {π : E → V} (hπ : Measurable π)
    {M : Kernel V Y} [IsMarkovKernel M] (h : localKL (P.map (Prod.map π id)) M = 0)
    (y : Y) :
    P⟦Prod.snd ⁻¹' {y} | mV.comap (π ∘ Prod.fst)⟧ =ᵐ[P]
      fun p => (M (π p.1)).real {y} := by
  have hm : Measurable (π ∘ (Prod.fst : E × Y → E)) := hπ.comp measurable_fst
  have he := (localKL_eq_zero_iff _ _).mp h
  change P.map (fun p => ((π ∘ Prod.fst) p,p.2)) =
    (P.map (fun p => ((π ∘ Prod.fst) p,p.2))).fst ⊗ₘ M at he
  rw [Measure.fst_map_prodMk hm measurable_snd] at he
  have hk := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hm measurable_snd he
  have hc := condDistrib_ae_eq_condExp (μ := P) hm measurable_snd (measurableSet_singleton y)
  refine hc.symm.trans ?_
  filter_upwards [ae_of_ae_map hm.aemeasurable hk] with p hp
  exact congrArg (fun μ : Measure Y => μ.real {y}) hp

/-- The exterior `E` can be infinite. Each projection `π n` keeps a
window containing the same interface `g`, decoded by `r n`. The interior
`Y` is countable, so the atom identities hold simultaneously. -/
theorem localKL_eq_zero_of_windows {V : ℕ → Type*} [mV : ∀ n, MeasurableSpace (V n)]
    (P : Measure (E × Y)) [IsFiniteMeasure P] (K : Kernel W Y) [IsMarkovKernel K]
    {g : E → W} (hg : Measurable g) (π : ∀ n, E → V n) (hπ : ∀ n, Measurable (π n))
    (hm : Monotone fun n => (mV n).comap (π n)) (hu : (⨆ n, (mV n).comap (π n)) = mE)
    (r : ∀ n, V n → W) (hr : ∀ n, Measurable (r n)) (he : ∀ n x, r n (π n x) = g x)
    (h : ∀ n, localKL (P.map (Prod.map (π n) id)) (K.comap (r n) (hr n)) = 0) :
    localKL P (K.comap g hg) = 0 := by
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (E × Y)) :=
    ⟨fun n => ((mV n).comap (π n)).comap Prod.fst,
      fun _ _ hij => MeasurableSpace.comap_mono (hm hij),
      fun n => (MeasurableSpace.comap_mono (hπ n).comap_le).trans measurable_fst.comap_le⟩
  have htop : (⨆ n, ℱ n) = mE.comap Prod.fst := by
    change (⨆ n, ((mV n).comap (π n)).comap (Prod.fst : E × Y → E)) = _
    rw [← MeasurableSpace.comap_iSup,hu]
  apply (localKL_eq_zero_iff_condKernel _ _).mpr
  suffices ha : ∀ y, ∀ᵐ x ∂P.fst, (P.condKernel x).real {y} = (K (g x)).real {y} by
    filter_upwards [ae_all_iff.mpr ha] with x hx
    exact ext_iff_measureReal_singleton.mpr hx
  intro y
  have hy := measurableSet_singleton y
  have hmeas : MeasurableSet {x | (P.condKernel x).real {y} = (K (g x)).real {y}} :=
    measurableSet_eq_fun (P.condKernel.measurable_coe hy).ennreal_toReal
      ((K.measurable_coe hy).comp hg).ennreal_toReal
  apply (ae_map_iff (μ := P) (f := Prod.fst) measurable_fst.aemeasurable hmeas).mpr
  have hc := condDistrib_ae_eq_condExp (μ := P) measurable_fst measurable_snd hy
  have hk : condDistrib Prod.snd Prod.fst P =ᵐ[P.fst] P.condKernel := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
    change P.map id = P.fst ⊗ₘ P.condKernel
    rw [Measure.map_id,Measure.disintegrate]
  have hk' := ae_of_ae_map (μ := P) (f := Prod.fst) measurable_fst.aemeasurable hk
  have hw : ∀ n, ∀ᵐ p ∂P, (P⟦Prod.snd ⁻¹' {y} | ℱ n⟧) p = (K (g p.1)).real {y} := by
    intro n
    have hn : ℱ n = (mV n).comap (π n ∘ Prod.fst) := MeasurableSpace.comap_comp
    rw [hn]
    filter_upwards [conditional_atom P (hπ n) (h n) y] with p hp
    exact hp.trans (congrArg (fun w => (K w).real {y}) (he n p.1))
  have ht := tendsto_ae_condExp (μ := P) (ℱ := ℱ)
    ((Prod.snd ⁻¹' {y} : Set (E × Y)).indicator fun _ => (1 : ℝ))
  rw [htop] at ht
  filter_upwards [hk',hc,ae_all_iff.mpr hw,ht] with p hkp hp hpn htend
  refine (congrArg (fun μ : Measure Y => μ.real {y}) hkp).symm.trans ?_
  exact hp.trans (tendsto_nhds_unique htend (tendsto_const_nhds.congr fun n => (hpn n).symm))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current
end
