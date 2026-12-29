module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ.Cost

/-! Transport the loss estimate through a signed linear combination of
fixed characters. The comparison family never depends on the test mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Infrared (Observable)
open scoped Topology InnerProductSpace

variable {ν : Bond.State} {S : LatticeFamily} {I : Finset Site} {δ : ℝ}


open XY (Charge)
open Infrared (Dipole)

variable {f : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {A : Dipole}
    {X Y : Observable} {θ : Charge Site}

theorem mixedCov_scale (ν : Bond.State) (c : ℝ) (X Y : Observable) :
    mixedCov ν (c • X) Y = c * mixedCov ν X Y := by
  rw [mixedCov_symm,mixedCov_symm ν X Y]
  simp only [mixedCov,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm _ c,integral_const_mul]

theorem mixedCov_plus (ν : Bond.State) (X Y Z : Observable) :
    mixedCov ν (X+Y) Z = mixedCov ν X Z + mixedCov ν Y Z := by
  rw [mixedCov_symm,mixedCov_symm ν X Z,mixedCov_symm ν Y Z]
  have hi (A : Observable) : Integrable (fun σ => Infrared.center ν Z σ * A σ) ν.toMeasure :=
    ((Infrared.center ν Z).continuous.mul A.continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [mixedCov,ContinuousMap.add_apply,mul_add,integral_add (hi _) (hi _)]

theorem loss.add {hS : IsRawField S} {h : Uniqueness.Realizes ν S f u Q}
    (hx : loss hS h X A δ) (hy : loss hS h Y A δ) :
    loss hS h (X + Y) A δ := by
  obtain ⟨B,hb,hh⟩ := hx
  obtain ⟨C,hc,hk⟩ := hy
  refine ⟨B+C,add_pos hb hc,?_⟩
  filter_upwards [hh,hk] with i hi hj
  dsimp only
  rw [mixedCov_plus,add_mul,add_mul]
  exact add_le_add hi hj

theorem letter_loss (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Uniqueness.Realizes ν S f u Q) (hp : A.Admissible) (ho : Beyond A)
    (hd : 0 < δ) (hu : δ < 1) (hθ : θ ∈ neutral) (c : ℝ) :
    loss hS h (c • cosine θ) A δ := by
  let z := probeUnit ν S f
  have ht := h.strict.tendsto_atTop
  obtain ⟨E,C,hc,hh⟩ := letter_sample hν hS z hp hθ hd hu
  obtain ⟨B,hb,hb'⟩ := budget_uniform (vanishing_reciprocal h.strict h.pos) hp
  refine ⟨(|c|+1) * C * B^δ * (1+E.card),by positivity,?_⟩
  filter_upwards [ht.eventually (predict_finset hν hS z E hu)] with i hi
  let a := reciprocal (u i) (h.pos i)
  let Y := Infrared.sample hS z a A
  have hs := Real.rpow_le_rpow (budget_nonneg z a hp) (hb' z i) hd.le
  rw [Real.mul_rpow hb.le (sq_nonneg _)] at hs
  dsimp only
  rw [mixedCov_scale]
  have hz := Real.rpow_nonneg
    (show 0 ≤ D ν (width 1 (u i)) * rms ν Y from mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (1-δ)
  calc
    _ ≤ (|c|+1) * |mixedCov ν (cosine θ) Y| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)
    _ ≤ (|c|+1) * (C * (B^δ * ((z a).val^2)^δ) *
        ((1+E.card) * (D ν (width 1 (u i)) * rms ν Y)^(1-δ))) := by
      refine mul_le_mul_of_nonneg_left ((hh a).trans ?_) (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs hc.le)
        ((hi (h.pos i) _ hp ho).trans (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left zero_le_one) hz))
        (Finset.sum_nonneg fun e _ => Real.rpow_nonneg (sample_nonneg hν hS z a hp e) _)
        (by positivity)
    _ = _ := by unfold Y a z; ring

theorem word_loss (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Uniqueness.Realizes ν S f u Q) (hX : InteriorWord X) (hp : A.Admissible)
    (ho : Beyond A) (hd : 0 < δ) (hu : δ < 1) : loss hS h X A δ := by
  suffices ∀ c : ℝ, loss hS h (c • X) A δ by simpa using this 1
  change X ∈ Submodule.span ℝ {F | ∃ θ ∈ neutral, F = cosine θ} at hX
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨q,hq,rfl⟩ := hx
    exact letter_loss hν hS h hp ho hd hu hq
  | zero =>
    intro c
    simpa using letter_loss hν hS h hp ho hd hu (one_mem neutral) 0
  | add x y _ _ hx hy =>
    intro c
    rw [smul_add]
    exact (hx c).add (hy c)
  | smul c y _ hy =>
    intro t
    rw [← mul_smul]
    exact hy _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Germ
end
