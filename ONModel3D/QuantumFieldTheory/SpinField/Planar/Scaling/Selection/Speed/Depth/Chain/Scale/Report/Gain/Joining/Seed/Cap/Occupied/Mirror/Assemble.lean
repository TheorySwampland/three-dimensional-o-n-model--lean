module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Exterior.Flatten

/-! Each exterior graph receives the very same graded word as on the original chart, even when the opposite chart is held fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Report (Grading)
open Acceleration.Support (Space toSlot toSingle)
open Precision.Chart.Child (display word indices)
open Precision.Visit (together flatten_word)
open Recovery.Letter (Word)
open Network.Flow.Slot (scale Mass)
open scoped Classical

variable {κ A : Type} {F : Frame κ}
    {m : ℕ} {V : Finset Site} {u b : ℝ} (ℓ : ℕ)
    (θ : Wide) (hA : 1 ≤ F.protect) (hs : (scale F ℓ).val/2 < 1/2)
    (M : Layout F ((scale F ℓ).val/2) b V.card)
local notation "r₀" => Subtype.val (scale F ℓ)
local notation "E₀" => Space F (r₀/2) r₀ {0}

open Occupied.Exterior (Admits)
variable {Q : Set (QFTInfra.Foundation.Point 2)} {B : ℝ} {o : F.Tables}
    (G : Grading F m) (hu : u < 1/2) (Y : A → Mass F u)
local notation "T₀" => Precision.Chart.Child.layout ℓ G hu (Equiv.toEmbedding (indices m))
local notation "pack₀" => pack ℓ θ hA hs M
local notation "word₀" => word ℓ G hu hA θ Y

theorem assembled {R : Mass F b →L[ℝ] ℝ} (h : Admits Q B θ o hA hu R)
    (x : ↥V → Word A m) :
    R (pack₀ (fun i => word₀ (x i))) =
      R ((together M T₀).product θ hA hu (Y ∘ flatten_word (Precision.Visit.panel x))) := by
  rw [pack_word]
  exact h.array M T₀ hs Y (Precision.Visit.panel x)

theorem assembled_pair {ψ : Mass F b →L[ℝ] Mass F b →L[ℝ] ℝ}
    (h₁ : ∀ z, Admits Q B θ o hA hu (ψ.flip z))
    (h₂ : ∀ z, Admits Q B θ o hA hu (ψ z)) (x y : ↥V → Word A m) :
    ψ (pack₀ (fun i => word₀ (x i))) (pack₀ (fun i => word₀ (y i))) =
      ψ ((together M T₀).product θ hA hu (Y ∘ flatten_word (Precision.Visit.panel x)))
        ((together M T₀).product θ hA hu (Y ∘ flatten_word (Precision.Visit.panel y))) :=
  (assembled ℓ θ hA hs M G hu Y (h₁ (pack₀ (fun i => word₀ (y i)))) x).trans
    (assembled ℓ θ hA hs M G hu Y (h₂ _) y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
