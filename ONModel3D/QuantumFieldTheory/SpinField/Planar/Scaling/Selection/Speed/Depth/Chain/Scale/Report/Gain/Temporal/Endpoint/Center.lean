module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Spatial.Approximation

/-! Centering a finite test commutes with every clipped posterior step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Finset Reference Meet.Reading
open Meet.Clipping (direct)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p q : Letters A} {b r N s : ℕ} {S V : Finset Site}

namespace Variation

theorem predict_sub_const {K : Channel b A} (hq : ∀ S x, 0 < entries q S x)
    (h : S ⊆ V) (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ) (c : ℝ) (y : ↥S → A) :
    predict hq h hK (fun x => f x - c) y = predict hq h hK f y - c := by
  unfold predict
  rw [Law.mean_sub, Law.mean_const]

theorem iterate_sub_const {K : Channel b A} {Q : ℕ → Letters A} {κ : ℝ}
    (hκ : 0 < κ) (hq : ∀ i, Lower (Q i) κ)
    (h : S ⊆ V) (hK : K.support S ⊆ V) (f : (↥S → A) → ℝ) (c : ℝ) (t : ℕ) :
    iterate hκ hq h hK (fun x => f x - c) t = fun x => iterate hκ hq h hK f t x - c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext y
    change predict (positive (hq t) hκ) h hK (iterate hκ hq h hK (fun x => f x - c) t) y =
      predict (positive (hq t) hκ) h hK (iterate hκ hq h hK f t) y - c
    rw [ih, predict_sub_const]

end Variation

namespace Spatial

theorem clipped_sub_const {K : Channel (width r) A} {Q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (Q j) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (c : ℝ) (t : ℕ) :
    clipped hc hκ hq h (fun x => f x - c) t = fun x => clipped hc hκ hq h f t x - c :=
  Variation.iterate_sub_const hκ hq (Critical.Cut.box_subset (Tree.le_combine s r))
    (Meet.Terminal.support hc s) (fun x => f (Meet.Reading.project (Critical.Cut.box_subset h) x)) c t

end Spatial

namespace Temporal

theorem direct_sub_const (p q : Letters A) (S : Finset Site) (f : (↥S → A) → ℝ) (c : ℝ) :
    direct (record p q S) (fun x => f x - c) = direct (record p q S) f := by
  change (∑ x, (entries p S x - entries q S x) * (f x - c)) =
    ∑ x, (entries p S x - entries q S x) * f x
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, sum_sub_distrib, total p S, total q S, sub_self, zero_mul, sub_zero]

theorem clipped_direct_sub_const {K : Channel (width r) A} {Q : ℕ → Letters A} {κ : ℝ}
    (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hq : ∀ j, Lower (Q j) κ)
    (h : N ≤ s) (f : Word A N → ℝ) (c : ℝ) (t : ℕ) (p q : Letters A) :
    direct (record p q (box s)) (Spatial.clipped hc hκ hq h (fun x => f x - c) t) =
      direct (record p q (box s)) (Spatial.clipped hc hκ hq h f t) := by
  rw [Spatial.clipped_sub_const]
  exact direct_sub_const p q (box s) (Spatial.clipped hc hκ hq h f t) c

end Temporal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
