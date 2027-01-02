module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Projection

/-! Transport a fixed measured period across a pair of consecutive discounted sequences. The same argument handles either orientation of the real time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Asymptotics Finset Meet Selection.Path Selection.Path.Series Network
open Move Lag
open Lag.Ordinary (Light Encodes)
open Meet.Weight (actual)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open scoped Topology

variable {l : Filter ℕ} {w J : ℕ → ℝ}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} {Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {v : Family ℕ X X} {p q : Family ℕ X Y}
    {d : ℕ → X}

open Secant (derivative)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace Y] [CompleteSpace X] [CompleteSpace G]
    {U : Family ℕ X (X →L[ℝ] Y)} {T : Y →L[ℝ] G}
    {M : Family ℕ X (G →L[ℝ] G)}

local notation "jac" => Series.identity ℕ X X + derivative v
local notation "period" => Series.identity ℕ X G + M
local notation "R₀" => outer_response T U
local notation "Z" => projected w J R T U

variable (m : ∀ k, Clock.Motion l w J k R d v) (hf : Forward l w J R v)
    (hU : BoundedCoeff l U) (ht : Translates l w d U (fun s => U (s+1)))
include m hf hU ht
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

omit m hf hU ht in
set_option maxHeartbeats 2700000 in
theorem transport {D : Family ℕ X (X →L[ℝ] X)}
    {H : Family ℕ X (G →L[ℝ] G)} {U₀ : Family ℕ X (X →L[ℝ] G)}
    {A B : ℕ → Family ℕ X (X →L[ℝ] X)}
    {J₀ J₁ : ℕ → Family ℕ X (X →L[ℝ] G)}
    (hw : PositiveScale l w) (hD : BoundedCoeff l D) (hP : BoundedCoeff l H)
    (hR : BoundedCoeff l U₀) (hA : Stacked l A)
    (hm : Modulo l w v (U₀ ⋄ D) (H ⋄ U₀))
    (h₀ : Parallel l w v J₀ (fun i => U₀ ⋄ A i))
    (h₁ : Parallel l w v J₁ (fun i => U₀ ⋄ B i))
    (hb : Parallel l w v B (fun i => D ⋄ A i)) :
    Parallel l w v J₁ (fun i => H ⋄ J₀ i) := by
  have hR' := Stacked.constant hR
  have hD' := Stacked.constant hD
  have hP' := Stacked.constant hP
  have hx := Parallel.constant hw (chain_bounded hR hD) (chain_bounded hP hR) hm
  have h₂ := h₁.trans ((hR'.refl (v := v)).chain hb)
  have h₃ := h₂.trans (Parallel.assoc (v := v) hw hR' hD' hA).symm
  have h₄ := h₃.trans (hx.chain hA.refl)
  have h₅ := h₄.trans (Parallel.assoc hw hP' hR' hA)
  exact h₅.trans (hP'.refl.chain h₀.symm)

omit m hf hU ht in
theorem transport_index {D : Family ℕ X (X →L[ℝ] X)}
    {H : Family ℕ X (G →L[ℝ] G)} {U₀ : Family ℕ X (X →L[ℝ] G)}
    {A : ℕ → Family ℕ X (X →L[ℝ] X)} {Z₁ : ℕ → Family ℕ X (X →L[ℝ] G)}
    (hw : PositiveScale l w) (up : Bool)
    (hD : BoundedCoeff l D) (hP : BoundedCoeff l H)
    (hR : BoundedCoeff l U₀) (hA : Stacked l A)
    (hm : Modulo l w v (U₀ ⋄ D) (H ⋄ U₀))
    (hz : Parallel l w v Z₁ (fun i => U₀ ⋄ A i))
    (hb : Parallel l w v (fun i => A (dst up i)) (fun i => D ⋄ A (src up i))) :
    Parallel l w v (fun i => Z₁ (dst up i)) (fun i => H ⋄ Z₁ (src up i)) :=
  transport (D := D) (H := H) (U₀ := U₀)
    (A := fun i => A (src up i)) (B := fun i => A (dst up i))
    (J₀ := fun i => Z₁ (src up i)) (J₁ := fun i => Z₁ (dst up i))
    hw hD hP hR (hA.index up).1 hm (hz.index hw up).1 (hz.index hw up).2 hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
