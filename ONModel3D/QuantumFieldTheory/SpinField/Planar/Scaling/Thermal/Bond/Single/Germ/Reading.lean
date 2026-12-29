module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Fitted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Cost

/-! Strong convergence of the true lattice centered truncations. Both the
truncation error and the empirical centering error vanish in uniform norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open Infrared (Dipole)

variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2}

theorem vector_close (ν : Bond.State) {X Y : Observable} {a : ℝ} (ha : 0 ≤ a)
    (he : ∀ σ, |X σ - Y σ| ≤ a) : ‖vector ν X - vector ν Y‖ ≤ a := by
  refine le_of_sq_le_sq ?_ ha
  rw [vector,vector,← map_sub,← real_inner_self_eq_norm_sq,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.sub_apply]
  have h := ((X.continuous.sub Y.continuous).mul
    (X.continuous.sub Y.continuous)).integrable_of_hasCompactSupport
      (μ := ν.toMeasure) (.of_compactSpace _)
  have hb (σ) : (X σ - Y σ) * (X σ - Y σ) ≤ a^2 :=
    (sq _).symm.le.trans ((sq_abs _).symm.le.trans (pow_le_pow_left₀
      (abs_nonneg _) (he σ) 2))
  simpa only [integral_const,probReal_univ,one_smul,Pi.mul_apply,Pi.sub_apply] using
    integral_mono h (integrable_const _) hb

theorem mean_close (ν : Bond.State) {X Y : Observable} {a : ℝ} (he : ∀ σ, |X σ - Y σ| ≤ a) :
    |(∫ σ, X σ ∂ν.toMeasure) - (∫ σ, Y σ ∂ν.toMeasure)| ≤ a := by
  have hi (Z : Observable) : Integrable Z ν.toMeasure :=
    Z.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_sub (hi X) (hi Y)]
  refine (abs_integral_le_integral_abs ..).trans ?_
  simpa only [integral_const,probReal_univ,one_smul,Pi.mul_apply,Pi.sub_apply] using
    integral_mono ((hi X).sub (hi Y)).abs (integrable_const _) he

def trimTest (Q : FieldLaw 2) (F : Bond.Test) :=
  F - BoundedContinuousFunction.const _ (∫ ω, F ω ∂Q.toMeasure)

theorem sample_average (ν : Bond.State) (hS : IsRawField S) (f : RealTest)
    (a : Spacing) (F : Bond.Test) :
    (∫ σ, Bond.sample ν hS f a F σ ∂ν.toMeasure) =
      ∫ ω, F ω ∂(law ν S (probeUnit ν S f) a).toMeasure := by
  rw [law,ProbabilityMeasure.toMeasure_map,integral_map
    ((lattice_scaled hS (probeUnit ν S f)) a).1.aemeasurable F.continuous.aestronglyMeasurable]
  rfl

theorem strong_centered (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (F : Bond.Test) {X : ℕ → Observable} {d : ℕ → ℝ}
    (ht : Tendsto d atTop (𝓝 0)) (hd : ∀ i, 0 ≤ d i)
    (he : ∀ i σ, |X i σ - Bond.sample ν hS f (reciprocal (u i) (h.pos i)) F σ| ≤ d i) :
    Strong hS f h.pos (fun i => vector ν (Infrared.center ν (X i))) (probe Q (trimTest Q F)) := by
  intro ε hε
  refine ⟨trimTest Q F,by simpa only [sub_self,norm_zero] using hε,?_⟩
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h.limit.1 F
  have hc := ((ht.add ht).add ((hm.sub_const (∫ ω, F ω ∂Q.toMeasure)).abs))
  rw [sub_self,abs_zero,add_zero,zero_add] at hc
  filter_upwards [hc.eventually_lt_const hε] with i hi
  let a := reciprocal (u i) (h.pos i)
  let Y := Bond.sample ν hS f a F
  let m := ∫ ω, F ω ∂Q.toMeasure
  let b := ∫ σ, Y σ ∂ν.toMeasure
  let c := ∫ σ, X i σ ∂ν.toMeasure
  have hc' : d i + d i + |b-m| < ε := by
    unfold b Y
    rw [sample_average]
    exact hi
  refine lt_of_le_of_lt (vector_close ν (by have := hd i; positivity) ?_) hc'
  intro σ
  change |(X i σ - c) - (Y σ - m)| ≤ _
  rw [sub_sub_sub_comm,add_assoc]
  exact (abs_sub _ _).trans (add_le_add (he i σ)
    ((abs_sub_le c b m).trans (add_le_add (mean_close ν (he i)) le_rfl)))

theorem fitted_strong (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (H : Dipole) (K : ℕ) :
    Strong hS f h.pos
      (fun i => vector ν (Infrared.center ν (fitted hS (probeUnit ν S f) (h.pos i) H K i)))
      (probe Q (trimTest Q (clip H K))) :=
  strong_centered hS h _ tolerance_zero (fun i => (tolerance_pos i).le)
    (fun i σ => clamp_error _ K i σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
