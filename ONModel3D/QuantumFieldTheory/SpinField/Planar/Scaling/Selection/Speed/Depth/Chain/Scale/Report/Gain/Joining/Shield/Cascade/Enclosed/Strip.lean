module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Enclosed.Volume

/-! A bounded strip can depend on the entire spin sample. Domination takes place inside the common outer volume before the comparison of its children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian MeasureTheory
open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist
open Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Wall (positive_prediction)
open scoped Classical

variable {m R : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
    {X : Fin m → Observable} {C : ℝ}

theorem masked_prediction {F Y : Observable} (hr : 0 < R)
    (hb : IsBoundedObservable Y) (hp : ∀ σ, 0 ≤ Y σ)
    (hf : Measurable F) (hf' : ∀ σ, |F σ| ≤ 1) :
    prediction (F * Y) R ≤ prediction Y R := by
  have hF : IsBoundedObservable F := ⟨hf,1,hf'⟩
  have hu := hF.mul hb
  refine (prediction_le_integral hr hu.1 (hu.integrable _)).trans ?_
  rw [positive_prediction hr hb hp]
  refine integral_mono (hu.integrable _).abs (hb.integrable _) fun σ => ?_
  rw [abs_mul,abs_of_nonneg (hp σ)]
  exact mul_le_of_le_one_left (hp σ) (hf' σ)

theorem enclosed_strip (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {m : ℕ} {x : Fin m → Site} {q : Fin m → ℕ}
      {X : Fin m → Observable} {R : ℕ},
      0 < R → (∀ i, 2 ≤ q i) → ApartAt x q →
      (∀ i, move (x i) (box (4*q i)) ⊆ box R) →
      (∀ i, IsBoundedObservable (X i)) →
      (∀ i, DependsOn (X i) (box (q i) : Set Site)) →
      (∀ i σ, 0 ≤ X i σ) → ∀ F : Observable, Measurable F →
      (∀ σ, 0 ≤ F σ ∧ F σ ≤ 1) →
      prediction (F * boxWord x X) R ≤ C^m * ∏ i, prediction (X i) (q i) := by
  obtain ⟨C,hC,h⟩ := enclosed ht
  refine ⟨C,hC,?_⟩
  intro m x q X R hr hq hx hR hb hs hp F hf hf'
  have hw : IsBoundedObservable (boxWord x X) := Transfer.group_bounded hb x _
  have hu (σ) : 0 ≤ boxWord x X σ := Finset.prod_nonneg fun i _ => hp i _
  exact (masked_prediction hr hw hu hf (fun σ =>
    (abs_of_nonneg (hf' σ).1).trans_le (hf' σ).2)).trans (h hr hq hx hR hb hs hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
