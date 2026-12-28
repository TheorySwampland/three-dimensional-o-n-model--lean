module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Growing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Separated.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-!
# Prediction errors for the two cubic components

Each physical width is handled independently. A bounded calibrated width is
constant on a suitable subsequence, and an unbounded one is compared with the
growing prescription using the convergent scalar from the original calibration.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed

open Critical Critical.Interaction NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Scaling Construction

namespace Calibrated

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B ε C M ρ : ℝ}
    {z : Spacing → Spacing} {D : Calibration} {c : Part}
    {a : ℕ → Spacing} {p : ℕ → ℕ} {X : Observable}

local notation "U" => fun R => template Δ B z R (polarization c)
local notation "V" => template Δ B z (D.base c) (polarization c)
local notation "w" => D.factor c
local notation "L" => D.coefficient c

private theorem rescale_prediction {X Y : ℕ → Observable} {u : ℕ → ℝ}
    (hX : ∀ k, IsBoundedObservable (X k)) (hY : ∀ k, IsBoundedObservable (Y k))
    (hu : Tendsto u atTop (𝓝 1))
    (he : Tendsto (fun k => prediction (X k - Y k) (p k)) atTop (𝓝 0))
    (hb : ∃ F : ℝ, 0 < F ∧ ∀ᶠ k in atTop, prediction (Y k) (p k) ≤ F) :
    Tendsto (fun k => prediction (u k • X k - Y k) (p k)) atTop (𝓝 0) := by
  obtain ⟨F, _, hF⟩ := hb
  have hl := (hu.abs.mul he).add ((hu.sub_const 1).abs.mul_const F)
  rw [mul_zero, sub_self, abs_zero, zero_mul, zero_add] at hl
  refine squeeze_zero' (.of_forall fun _ => prediction_nonneg _ _) ?_ hl
  filter_upwards [hF] with k hk
  have h := prediction_recombine (hX k) (hY k) (u k) 1 (p k)
  rw [one_smul, mul_one] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (abs_nonneg _)))

private theorem basic_width (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {W : Width} (hW : Fits D a W) (hb : BasicWidth W)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readPart Δ B z D (a k) k (polarization c) c W -
        readPart Δ B z D (a k) k (polarization c) c .reference) (p k))
      atTop (𝓝 0) := by
  cases W with
  | reference => simp [prediction, finiteExpectation]
  | growing R => exact h.tendsto_growing_width hε hf hs ha hW hρ hp
  | calibrated R =>
    obtain ⟨m, hm⟩ := hb
    have he : R = fun _ => m := funext hm
    rw [he] at hW ⊢
    obtain ⟨_, hcut⟩ := hW.1.exists
    exact h.tendsto_constant_width ha m hcut hρ hp

/-- The calibrated prescription may oscillate between bounded and unbounded
widths. It has the same vanishing prediction error as the other prescriptions. -/
theorem tendsto_polarization (h : Calibrated ν Δ B z D) (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε C) (hs : TemplateStart ν Δ B z c ε M)
    (ha : Vanishing a) {W : Width} (hW : Fits D a W)
    (hρ : 0 < ρ) (hp : Tendsto (fun k => (a k).val * (p k : ℝ)) atTop (𝓝 ρ)) :
    Tendsto (fun k => prediction
      (readPart Δ B z D (a k) k (polarization c) c W -
        readPart Δ B z D (a k) k (polarization c) c .reference) (p k))
      atTop (𝓝 0) := by
  refine tendsto_of_subseq_tendsto fun φ hφ => ?_
  obtain ⟨ψ, hψ, S, u, hS, hb, hu, he⟩ :=
    exists_width_subseq h (fun _ : Unit => fun _ => W) (fun _ _ => hW) hφ
  have hsub := hφ.comp hψ.tendsto_atTop
  have ha' : Vanishing (a ∘ φ ∘ ψ) := ha.comp hsub
  have hp' : Tendsto (fun k => ((a ∘ φ ∘ ψ) k).val * ((p ∘ φ ∘ ψ) k : ℝ))
      atTop (𝓝 ρ) := hp.comp hsub
  have herr := h.basic_width hε hf hs ha' (hS () c) (hb () c) hρ hp'
  have hbd := h.reference_part_bound hε hf ha' hρ hp'
  refine ⟨ψ, ?_⟩
  refine (rescale_prediction
    (fun k => IsBoundedObservable.of_continuous
      (readPart_continuous Δ B z D ((a ∘ φ ∘ ψ) k) k (polarization c) c (S () c)))
    (fun k => IsBoundedObservable.of_continuous
      (readPart_continuous Δ B z D ((a ∘ φ ∘ ψ) k) k (polarization c) c .reference))
    (hu () c) herr hbd).congr fun k => ?_
  simp only [Function.comp_apply, he () c]
  rfl

end Calibrated

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed
end
