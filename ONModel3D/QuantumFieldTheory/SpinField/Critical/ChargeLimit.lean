module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.InsertionChain
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeTransfer

/-! The coefficient estimate is stable under both limits defining the
field. First remove a common finite cutoff and then use the already
convergent mixed moments, without a further extraction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {i : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hg : ∀ x, 0 ≤ spinTwoPoint ν x} {F : Spacing → SpinConfiguration N → Field N}
  {a : ℕ → Spacing} {μ : FieldLaw N} {I : Type} [Fintype I]

theorem tendsto_cutoff_indexed (hF : IsLatticeField (varianceUnit ν hg) F)
    (b : Spacing) (l : I → Fin N) (f : I → RealTest) :
    Tendsto (fun S => ∫ σ, ∏ j, cutoff ν b (l j) (f j) S σ ∂ν.toMeasure) atTop
      (𝓝 (∫ σ, ∏ j, F b σ (componentTest (l j) (f j)) ∂ν.toMeasure)) := by
  let e := (Fintype.equivFin I).symm
  simpa only [Function.comp_apply,← Equiv.prod_comp e] using tendsto_cutoff_product hF b (l ∘ e) (f ∘ e)

theorem tendsto_field_indexed (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ)
    (l : I → Fin N) (f : I → RealTest) :
    Tendsto (fun k => ∫ σ, ∏ j, F (a k) σ (componentTest (l j) (f j)) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, ∏ j, ω (componentTest (l j) (f j)) ∂μ.toMeasure)) := by
  let e := (Fintype.equivFin I).symm
  have h := (hl.2 (Fintype.card I) (fun j => componentTest (l (e j)) (f (e j)))).2.2
  simp only [hF.mixedMoment_map] at h
  simpa only [mixedMoment,← Equiv.prod_comp e] using h

theorem LatticeSourceEstimate.grid (h : LatticeSourceEstimate ν i)
    (hF : IsLatticeField (varianceUnit ν hg) F) (b : Spacing)
    [DecidableEq I] (l : I → Fin N) (f g : I → RealTest) (d : I → ℝ)
    (hf : ∀ j x, |f j x| ≤ g j x) (hd : ∀ j, 0 < d j) :
    |∫ σ, ∏ j, F b σ (componentTest (l j) (f j)) ∂ν.toMeasure| ≤
      Real.exp (offDiagonal d (fun j k =>
        ∫ σ, F b σ (componentTest i (g j)) * F b σ (componentTest i (g k))
          ∂ν.toMeasure)) / ∏ j, d j := by
  let K (S : Finset Site) (j k : I) :=
    ∫ σ, cutoff ν b i (g j) S σ * cutoff ν b i (g k) S σ ∂ν.toMeasure
  refine le_of_tendsto_of_tendsto (tendsto_cutoff_indexed hF b l f).abs
    (tendsto_offDiagonal d (K := K) (fun j k => tendsto_cutoff_pair hF b i (g j) (g k))) ?_
  filter_upwards with S
  refine h I S l (fun j => sampleCoeff ν b (f j)) (fun j => sampleCoeff ν b (g j)) d ?_ hd
  intro j x _
  have hc := (amplitude_pos hg (meshRadius_pos b)).le
  rw [sampleCoeff,abs_mul,abs_of_nonneg hc,sampleCoeff]
  exact mul_le_mul_of_nonneg_left (hf j _) hc

theorem LatticeSourceEstimate.limit (h : LatticeSourceEstimate ν i)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) : JointChargeMoments μ i := by
  intro J inst dec l f g d _ hf hd
  let K (m : ℕ) (j k : J) :=
    ∫ σ, F (a m) σ (componentTest i (g j)) * F (a m) σ (componentTest i (g k)) ∂ν.toMeasure
  exact le_of_tendsto_of_tendsto (tendsto_field_indexed hF hl l f).abs
    (tendsto_offDiagonal d (K := K) (fun j k => tendsto_windowPair hF hl i (g j) (g k)))
    (Eventually.of_forall fun m => h.grid hF (a m) l f g d hf hd)

/-- A common periodic approximation controls the entire insertion
family along every mesh with the given field limit. -/
theorem insertion_of_periodic {α : Type} {L : Filter α} [L.NeBot]
    {T : α → Type} [∀ k, AddCommGroup (T k)] [∀ k, Fintype (T k)]
    (π : ∀ k, Site →+ T k) (ρ : ∀ k, ProbabilityMeasure (T k → Spin N))
    (ht : Tendsto (fun k => periodLaw (π k) (ρ k)) L (𝓝 ν))
    (hc : ∀ᶠ k in L, FiniteSourceEstimate (ρ k) i)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hF : IsLatticeField (varianceUnit ν hg) F)
    (ha : Vanishing a) (hl : HasFieldLimit atTop (fun j => ν.map (F (a j))) μ) :
    JointSeparatedBound μ ∧ JointInsertionChainBound μ := by
  have h := latticeSourceEstimate_of_tendsto ht (hc.mono fun k hk => hk.periodLaw (π k))
  exact (h.limit hF hl).insertion hr hs hF ha hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
