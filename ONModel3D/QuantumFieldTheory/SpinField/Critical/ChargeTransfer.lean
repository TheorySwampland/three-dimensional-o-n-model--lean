module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChainWeight
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.SourceFold

/-! Transfer the finite zero-field coefficient inequality to an
infinite lattice law. A quotient need not be injective on the
chosen sites. Folding preserves majorization by nonnegative sources. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {N : ℕ+} {T : Type} [Fintype T]
  {ν : ProbabilityMeasure (SpinConfiguration N)} {i : Fin N}

def FiniteSourceEstimate (ρ : ProbabilityMeasure (T → Spin N)) (i : Fin N) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (l : I → Fin N)
    (c C : I → T → ℝ) (d : I → ℝ), (∀ j x, |c j x| ≤ C j x) → (∀ j, 0 < d j) →
    |∫ η, ∏ j, Charge.axisSum (l j) (c j) η ∂ρ.toMeasure| ≤
      Real.exp (offDiagonal d (fun j k =>
        ∫ η, Charge.axisSum i (C j) η * Charge.axisSum i (C k) η ∂ρ.toMeasure)) / ∏ j, d j

def LatticeSourceEstimate (ν : ProbabilityMeasure (SpinConfiguration N)) (i : Fin N) : Prop :=
  ∀ (I : Type) [Fintype I] [DecidableEq I] (S : Finset Site) (l : I → Fin N)
    (c C : I → Site → ℝ) (d : I → ℝ), (∀ j, ∀ x ∈ S, |c j x| ≤ C j x) → (∀ j, 0 < d j) →
    |∫ σ, ∏ j, weightedSpin S (c j) σ (l j) ∂ν.toMeasure| ≤
      Real.exp (offDiagonal d (fun j k =>
        ∫ σ, weightedSpin S (C j) σ i * weightedSpin S (C k) σ i ∂ν.toMeasure)) / ∏ j, d j

omit [Fintype T] in
theorem abs_foldSource [AddCommGroup T] [DecidableEq T] (π : Site →+ T) {S : Finset Site}
    {c C : Site → ℝ} (hc : ∀ x ∈ S, |c x| ≤ C x) (x : T) :
    |foldSource π S c x| ≤ foldSource π S C x :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ hy => hc _ (Finset.mem_filter.mp hy).1)

theorem FiniteSourceEstimate.periodLaw [AddCommGroup T] {ρ : ProbabilityMeasure (T → Spin N)}
    (h : FiniteSourceEstimate ρ i) (π : Site →+ T) :
    LatticeSourceEstimate (periodLaw π ρ) i := by
  classical
  intro I inst dec S l c C d hc hd
  have hprod : Continuous fun σ : SpinConfiguration N => ∏ j, weightedSpin S (c j) σ (l j) :=
    continuous_finsetProd _ fun _ _ => continuous_weightedSpin_apply _ _ _ _
  have hpair (j k) : Continuous fun σ : SpinConfiguration N =>
      weightedSpin S (C j) σ i * weightedSpin S (C k) σ i :=
    (continuous_weightedSpin_apply _ _ _ _).mul (continuous_weightedSpin_apply _ _ _ _)
  have he := h I l (fun j => foldSource π S (c j)) (fun j => foldSource π S (C j)) d
    (fun j => abs_foldSource π (hc j)) hd
  simp only [axisSum_foldSource] at he
  simp only [integral_periodLaw π ρ hprod,integral_periodLaw π ρ (hpair _ _)]
  exact he

theorem tendsto_offDiagonal {α I : Type} [Fintype I] [DecidableEq I] {L : Filter α}
    (d : I → ℝ) {K : α → I → I → ℝ} {G : I → I → ℝ}
    (h : ∀ j k, Tendsto (fun a => K a j k) L (𝓝 (G j k))) :
    Tendsto (fun a => Real.exp (offDiagonal d (K a)) / ∏ j, d j) L
      (𝓝 (Real.exp (offDiagonal d G) / ∏ j, d j)) := by
  unfold offDiagonal
  apply Tendsto.div_const
  apply Tendsto.rexp
  exact tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun k _ =>
    (h j k).const_mul _

theorem latticeSourceEstimate_of_tendsto {α : Type} {L : Filter α} [L.NeBot]
    {ρ : α → ProbabilityMeasure (SpinConfiguration N)} (hρ : Tendsto ρ L (𝓝 ν))
    (h : ∀ᶠ a in L, LatticeSourceEstimate (ρ a) i) : LatticeSourceEstimate ν i := by
  intro I inst dec S l c C d hc hd
  have ht {f : SpinConfiguration N → ℝ} (hf : Continuous f) :
      Tendsto (fun a => ∫ σ, f σ ∂(ρ a).toMeasure) L (𝓝 (∫ σ, f σ ∂ν.toMeasure)) :=
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨f,hf⟩ : C(SpinConfiguration N, ℝ))).continuousAt.tendsto.comp hρ
  have hp := ht (continuous_finsetProd Finset.univ fun j _ =>
    continuous_weightedSpin_apply N S (c j) (l j))
  have hk (j k) := ht ((continuous_weightedSpin_apply N S (C j) i).mul
    (continuous_weightedSpin_apply N S (C k) i))
  refine le_of_tendsto_of_tendsto hp.abs (tendsto_offDiagonal d
    (K := fun a j k => ∫ σ, weightedSpin S (C j) σ i * weightedSpin S (C k) σ i
      ∂(ρ a).toMeasure) hk) ?_
  filter_upwards [h] with a ha
  exact ha I S l c C d hc hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
