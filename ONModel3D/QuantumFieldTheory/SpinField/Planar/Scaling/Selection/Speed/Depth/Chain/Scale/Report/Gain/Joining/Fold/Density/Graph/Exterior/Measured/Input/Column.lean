module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Template
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The centered charge and every measured inner template have the same shell decay. Choose the logarithmic loss after the physical depth and retain the specified long-step exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input

open Critical Network Network.Flow Finset MeasureTheory PowerSeries
open WordJet (Direction testNorm)
open Flow.Mark (Space Book Leg token)
open Lag.Puncture.Tile (address)
open QFTInfra.Foundation (Point)
open Lag.Endcap
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (s j : ℕ) (x y : X) (g : Sphere) (w : Multiset Leg)


open Filter Real
open Meet (PositiveScale window depth)
open QFTInfra.Foundation (Point)
variable [Fintype κ] {F N mark U V}
    {l : Filter ℕ} {w₀ : ℕ → ℝ} {b : Book κ}

set_option maxHeartbeats 1500000 in
theorem columns (h : Decay.Bounded l w₀ F N mark U V) (hw : PositiveScale l w₀)
    (he : F.ends = b.ends) (k : ℕ) :
    ∃ δ ∈ Set.Ioc (0:ℝ) (log 2), ∀ B : ℕ, ∀ᶠ D : ℕ in atTop,
    ∀ ε > (0:ℝ), ∀ᶠ s in l,
    let j := depth w₀ D s
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ t : ℤ, |(t:ℝ)| ≤ B*window w₀ s → ∀ z : Point 2,
    ∀ n : ℕ, (n:ℝ) ≤ B*window w₀ s → ∀ i : κ,
    testNorm k 1 (shell F b (sphere F N mark U V s j x y) (z,F.tone t) n i) ≤
      exp (ε*window w₀ s-δ*n) := by
  obtain ⟨δ,hδ,hb⟩ := h.window hw k
  refine ⟨min δ (log 2),⟨lt_min hδ (Real.log_pos one_lt_two),min_le_right ..⟩,?_⟩
  intro B
  filter_upwards [hb B] with D hd ε hε
  filter_upwards [hd (ε/2) (half_pos hε),
    Cost.fixed hw (half_pos hε) (Cost.weight F * ((k:ℝ)+1))]
    with s hs hc j x y hx hy t ht z n hn i
  let E := exp (ε/2*window w₀ s-δ*n)
  have hp : 0 < E := Real.exp_pos _
  rw [shell_read b _ he]
  refine (Cost.weighted (Cost.right F i) (by positivity : 0 ≤ ((k:ℝ)+1)*E)
    (fun d => plain F N mark U V s j x y (z,F.tone t) d n k
      (fun u hu => (hs x y hx hy t ht n hn d u hu).2))).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hc hp.le).trans ?_
  unfold E
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left δ (log 2)) (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Input
end
