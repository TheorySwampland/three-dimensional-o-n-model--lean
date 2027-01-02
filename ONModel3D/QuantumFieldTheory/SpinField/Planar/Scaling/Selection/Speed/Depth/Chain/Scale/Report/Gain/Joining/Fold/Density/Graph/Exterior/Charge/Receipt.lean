module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Sample

/-! An unnormalized column records one actual integral for every template and one more for the vacuum. Its entries can be recombined before any approximation is made. -/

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


open MeasureTheory Finset
open Reconcile.Dynamic (dual)
open Measured.Input (sphere)

variable (F : Frame κ) (N : Tuning κ)
    (mark : Fin 2 → A → ℝ) (U : ℤ → Reference.Expansion ℕ A X)
    (V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction)
    (b : Book κ) (L : Space Direction →ₗ[Direction] Direction) (s J : ℕ)
    (x y : X) (g : Sphere) (T i : ℕ)

def receipt (c : Option (Fin F.ends.count)) :=
  ∑ j ∈ range T, ∫ z in region F N c j, sample F mark U V b L s J x y g i c j z

local notation "Y" => Measured.Input.sphere F N mark U V s J x y
local notation "R₀" => receipt F N mark U V b L s J x y g T i

variable {F b g}
    (hf : Flow.Fit F) (hp : Flow.Slot.Placement F (1/3)) (he : F.ends = b.ends)
    (hg : ∃ t : ℤ, g.2.val = F.period^t)

include hf hg

theorem bare_receipt :
    coeff i (Measured.bare F b L (dual b L) Y g T) = (R₀) none := by
  rw [Measured.Input.bare N mark U V s J x y L (dual b L) T i hf hg Flow.vacant,receipt]
  exact sum_congr rfl fun j _ =>
    sample_integral F N mark U V b L s J x y g i none j

include hp he in
theorem tail_receipt (d : κ) :
    coeff i (Measured.tail F b L (dual b L) Y g T d) =
      ∑ l, F.ends.right d l * (R₀) (some l) := by
  rw [Measured.Input.tail N mark U V s J x y L (dual b L) T i he hf hp hg Flow.vacant,sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [receipt,mul_sum]
  exact sum_congr rfl fun j _ => congrArg (F.ends.right d l * ·)
    (sample_integral F N mark U V b L s J x y g i (some l) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
