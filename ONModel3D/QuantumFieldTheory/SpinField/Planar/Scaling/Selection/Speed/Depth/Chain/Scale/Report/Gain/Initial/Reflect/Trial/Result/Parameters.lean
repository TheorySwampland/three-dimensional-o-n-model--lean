module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Result.Cover
import Mathlib.Tactic.Positivity

/-! Choose the short comparison radius and the interior. The
moment and single-step inputs then give a setting for all larger
reported and summation boxes at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reference (Homogeneous Letters)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

theorem parameters (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ B : ℕ → ℝ,
    ∃ C : ℝ, 1 ≤ C ∧ ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (h : Reported ν p P κ δ),
      δ ≤ δ₀ → 1 ≤ L → Homogeneous p →
      Tame ν.toMeasure B (fun σ => reading L σ - ∫ τ, reading L τ ∂ν.toMeasure) →
      ∀ ℓ m r n R : ℕ, 64 ≤ ℓ → 64*ℓ^4 ≤ m → r+2*m+2*ℓ ≤ n → n+m ≤ R →
      ∃ u t, Setting h ℓ m r n R u t (siteRate C c ℓ) (Real.exp (c*ℓ)) := by
  obtain ⟨δ₁,A₁,a₁,hδ₁,hA₁,ha₁,hstep⟩ := step_error hν
  obtain ⟨δ₂,A₂,a₂,hδ₂,hA₂,ha₂,htr⟩ := increment_truncation hν
  obtain ⟨δ₃,hδ₃,hpred⟩ := prediction hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),fun κ hκ hκ' B => ?_⟩
  obtain ⟨K,hK,A₃,hA₃,a₃,ha₃,hpred⟩ := hpred κ hκ hκ' B
  obtain ⟨C,hC,hKC,c,hc,hcvr⟩ := exponential_cover hK hA₁ hA₂ hA₃ ha₁ ha₂ ha₃
  refine ⟨C,hC,c,hc,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hh hT ℓ m r n R hℓ hm hr hR
  obtain ⟨e₁,e₂,e₃⟩ := show δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ δ₃ by
    simpa only [le_min_iff] using hδ
  let t := ℓ / 4
  let u := n - 2*ℓ
  have ht : 16 ≤ t := by unfold t; omega
  have h₁ : 2*t ≤ ℓ := by unfold t; omega
  have h₂ : ℓ ≤ 8*t := by unfold t; omega
  have h₃ : r+2*m ≤ u := by unfold u; omega
  have h₄ : u+2*ℓ ≤ n := by unfold u; omega
  have hw := cone_size (by omega : 1 ≤ ℓ) (by omega : t ≤ ℓ) hm
  have hw' : n+t ≤ R := by omega
  obtain ⟨ha,hb,hd⟩ := hcvr ℓ t h₂
  obtain ⟨hfour,hpr⟩ := hpred h e₃ hL hh hT hℓ (by omega : n+3*ℓ ≤ R)
  refine ⟨u,t,hν,hh,hℓ,hm,h₃,h₄,hR,ht,h₁,?_,Real.one_le_exp (by positivity),?_,?_,?_,?_⟩
  · exact mul_nonneg (zero_le_one.trans hC) (Real.exp_pos _).le
  · intro i hi
    have hi' := Critical.Cut.box_subset (show n ≤ R by omega) hi
    exact (hstep h e₁ ht (window_box hi hw') (self_future u t hi') (future_subset ..)).trans ha
  · intro i hi T hT'
    exact (htr h e₂ ht hw' i hi T hT').trans hb
  · exact fun i hi => (hpr i hi).trans hd
  · exact fun i hi => (hfour i hi).trans (siteRate_fourth hKC c ℓ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
