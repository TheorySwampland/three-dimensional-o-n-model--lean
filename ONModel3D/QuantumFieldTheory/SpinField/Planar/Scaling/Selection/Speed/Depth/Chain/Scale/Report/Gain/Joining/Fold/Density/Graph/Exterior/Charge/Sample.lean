module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Input.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Region

/-! The physical vacuum vanishes pointwise for the empty word. At every other retained shell the sampled integral equals the original centered magnetic integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter Network Critical WordJet
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Network.Flow.Mark (Space Book)
open Selection.Path.Series (Family)
open Meet.Resolvent (Sequence)
open Meet (window depth PositiveScale)
open QFTInfra.Foundation (Point radius)
open PowerSeries (coeff)
open scoped Classical Topology

variable {κ X A : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {q : Family ℕ X (Table.Map F.Tone)}
    {l : Filter ℕ} {w : ℕ → ℝ} {o : F.Tables} {α : Wide} {b : Book κ} {N : Tuning κ}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2048


open MeasureTheory
open Flow.Joint.Density.Annulus (remote)
open Reconcile.Dynamic (state dual)

variable (F : Frame κ) (N : Tuning κ) (mark : Fin 2 → A → ℝ)
    (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (L : Space Direction →ₗ[Direction] Direction) (s J : ℕ)
    (x y : X) (g : Sphere) (i : ℕ) (c : Option (Fin F.ends.count)) (j : ℕ)

theorem sample_integrable :
    IntegrableOn (sample F mark U V b L s J x y g i c j) (region F N c j) :=
  rescale_integrable F N g c j _ (Measured.Input.integrable_signed F N mark U V s J x y
    g Flow.vacant (index c j) (state b L (dual b L) F (scene F c g j)) i)

theorem sample_integral :
    (∫ z in remote F N (Flow.vacant,g) (index c j),
      Measured.Input.signed F mark U V s J x y g (state b L (dual b L) F (scene F c g j)) i z) =
    ∫ z in region F N c j, sample F mark U V b L s J x y g i c j z :=
  rescale_integral F N g c j _

omit [Fintype κ] in
theorem scene_size : (scene F c g j).1 = (scene F c Frame.unit j).1 := by
  cases c <;> cases j <;> rfl

theorem sample_empty (hf : Flow.Fit F) (hc : (scene F c Frame.unit j).1 = 0) (z : Point 2) :
    sample F mark U V b L s J x y g i c j z = 0 := by
  have hv := Flow.Joint.Density.vacant_eq ((scene_size F g c j).trans hc)
  have ht (p : Site) : Measured.Input.site F mark U V s J x y g p 1 = 0 := by
    simpa only [Multiset.map_zero,Multiset.prod_zero,Measured.Input.neutral] using
      Measured.Input.site_word F mark U V s J x y g 0 p
  rw [sample,hv,Measured.state_one b _ _ hf,Measured.Input.signed,ht,map_zero,mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
