module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Fixed

/-! In a neighborhood of the reference sheet the unshifted sums give the exact static point border. This statement is simultaneous for every argument of the column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network
open Network.Flow (Frame Wide Tuning)
open Boundary (level slice ladder anchor embed center inject top bottom)
open scoped Classical Topology _root_.Ring

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1536

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {γ : ℝ} (s : F.Solvable ι N r o V) (u : Wide)

local notation "X₀" => (κ ⊕ Fin 2) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "D₀" => (Fin r → ℝ) →L[ℝ] (κ ⊕ Fin 2) → ℝ

variable [Nonempty κ]

def pTerm (T : F.Tables) (j : ℕ) : (X₀) →L[ℝ] X₀ :=
  F.release j • Boundary.embed (Flow.matrix (Boundary.level _ j (Boundary.slice _ u ((Boundary.ladder s s.climb rfl).map T))))

def zTerm (T : F.Tables) (j : ℕ) : (X₀) →L[ℝ] X₀ :=
  (1/2:ℝ)^j • Boundary.center (Boundary.level _ j (Boundary.slice _ u ((Boundary.anchor s).map T)))

theorem static (h : F.Paid N F.bound) :
    ∀ᶠ T in 𝓝 o, ∀ y, HasSum (fun j => pTerm s u T j y - zTerm s u T j y)
      (Flow.borderBase N.normal y - Boundary.point s u T y) := by
  let A := F.propagator s.ladder rfl s.climb rfl
  let B := F.fixed N (F.geometric s.climb rfl) rfl
  filter_upwards [template_static s,colors_static s h,(A.elim B rfl rfl).sampled_eq rfl]
    with T hp hz he y
  change HasSum _ (Flow.borderBase N.normal y -
    Flow.border N.normal ((A.elim B rfl rfl).sampled u T) y)
  erw [he,Flow.Symbol.elim_form]
  exact blocks (hp u) (hz u) N.normal y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
