module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Step
import Mathlib.Tactic.Ring

/-! Use a single transfer for the product of all children after the strip has been attached. Only measurability, range and support are required of the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian MeasureTheory Filter Real
open Construction
open Shell (mirror mirror_nonneg)
open Construction.Displacement (InBox mirror_antitone)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p B C : ℝ}

open StatisticalMechanics

variable {m r : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable}
    {F : Observable}

theorem strip_supported (hh : ∀ i, move (x i) (box (4*q i)) ⊆ box r)
    (hs : ∀ i, DependsOn (X i) (box (q i) : Set Site))
    (hf : DependsOn F (box r : Set Site)) :
    DependsOn (F * boxWord x X) (box r : Set Site) := by
  have hv (i) : DependsOn (X i ∘ shift (x i)) (box r : Set Site) := by
    refine (shift_dependsOn (hs i) _).mono (Finset.coe_subset.mpr ?_)
    exact (Finset.map_subset_map.mpr (Critical.Cut.box_subset (by omega))).trans (hh i)
  intro σ τ he
  exact congrArg₂ (· * ·) (hf he) (Finset.prod_congr rfl fun i _ => hv i he)

theorem enclosed_transfer (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {p B : ℝ},
      IsFreeBoundaryState betaChi ν → 0 < p → 0 ≤ B → Shell.Transfers ν p B →
      ∀ᶠ r : ℕ in atTop, ∀ L : ℕ, 2*r ≤ L → ∀ t > (0:ℝ), t*r ≤ L →
      ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ} {X : Fin m → Observable},
      (∀ i, 2 ≤ q i) → ApartAt x q → (∀ i, move (x i) (box (4*q i)) ⊆ box r) →
      (∀ i, IsBoundedObservable (X i)) → (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
      (∀ i σ, 0 ≤ X i σ) → ∀ u : Fin m → ℝ, (∀ i, prediction (X i) (q i) ≤ u i) →
      ∀ F : Observable, Measurable F → (∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) →
      DependsOn F (box r : Set Site) → ∀ δ : ℝ,
      mirror ν (F * boxWord x X) (2*r) ≤ 2*δ*(C^m * ∏ i, u i) →
      prediction (F * boxWord x X) L ≤ B * (t^(-p) + 2*δ) * (C^m * ∏ i, u i) := by
  obtain ⟨C,hC,h⟩ := enclosed_strip ht
  refine ⟨C,hC,?_⟩
  intro ν p B hν hp hB hT
  filter_upwards [enclosed_step hν hp hB hT,eventually_gt_atTop 0]
    with r hr h₀ L hL t ht' htL m x q X hq hx hh hb hs hz u hu F hf hf' hd δ hm
  have hF : IsBoundedObservable F := ⟨hf,1,fun σ => (abs_of_nonneg (hf' σ).1).trans_le (hf' σ).2⟩
  have hW : IsBoundedObservable (boxWord x X) := Transfer.group_bounded hb x _
  have hM := (h h₀ hq hx hh hb hs hz F hf hf').trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => prediction_nonneg ..)
      (fun i _ => hu i)) (pow_nonneg hC.le m))
  exact (hr L hL t ht' htL _ (hF.mul hW) (strip_supported hh hs hd) _ _ hM hm).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
