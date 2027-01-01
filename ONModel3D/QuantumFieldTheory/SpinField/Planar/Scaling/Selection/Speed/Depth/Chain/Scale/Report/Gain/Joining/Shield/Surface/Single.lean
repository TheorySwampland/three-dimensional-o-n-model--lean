module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Width

/-! Pairwise protection on one chart, allowing nested marked chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

variable {w : Flow.Family} {i j : Fin w.1}

theorem separate (hD : 0 < D) (h : 2*D ≤ A) (hB : 1 ≤ B)
    (hi : QFTInfra.Foundation.radius (w.2 i).center ≤ 2) (hj : QFTInfra.Foundation.radius (w.2 j).center ≤ 2)
    (hp : Apart A B (w.2 i) (w.2 j)) :
    (Graph.single z hz w).Separate D B i j := by
  change D * (Atlas.unit (w.2 i).center * (w.2 i).last B) +
    D * (Atlas.unit (w.2 j).center * (w.2 j).last B) <
    dist (Atlas.chart z (w.2 i).center) (Atlas.chart z (w.2 j).center)
  unfold Apart at hp
  linarith only [hp,double_length z hi hj,doubled hD h hB (w.2 i),doubled hD h hB (w.2 j)]

theorem enclosed (hD : 0 < D) (h : 2*D ≤ A) (hB : 1 ≤ B)
    (hj : QFTInfra.Foundation.radius (w.2 j).center ≤ 2) (hp : Within A B (w.2 i) (w.2 j)) :
    (Graph.single z hz w).Enclosed D B i j := by
  change dist (Atlas.chart z (w.2 i).center) (Atlas.chart z (w.2 j).center) +
    D * (Atlas.unit (w.2 i).center * (w.2 i).last B) <
    Atlas.unit (w.2 j).center * (w.2 j).hole D
  have h₁ := mul_pos hD (mul_pos (Atlas.unit_pos _) ((w.2 i).last_pos hB) :
    0 < Atlas.unit (w.2 i).center * (w.2 i).last B)
  refine lt_of_le_of_lt (add_le_add (Atlas.chart_short ..) ?_) (hp.trans_le (hole_large hD h _ hj))
  linarith only [h₁,doubled hD h hB (w.2 i)]

theorem protected_chart (hD : 0 < D) (h : 2*D ≤ A) (hB : 1 ≤ B)
    (hw : ∀ i, QFTInfra.Foundation.radius (w.2 i).center ≤ 2) (hl : Legal A B w.2) :
    (Graph.single z hz w).Protected D B := by
  intro i j hij
  rcases hl hij with hi|hi|hi
  · exact Or.inl (separate hD h hB (hw i) (hw j) hi)
  · exact Or.inr (Or.inl (enclosed hD h hB (hw j) hi))
  exact Or.inr (Or.inr (enclosed hD h hB (hw i) hi))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
