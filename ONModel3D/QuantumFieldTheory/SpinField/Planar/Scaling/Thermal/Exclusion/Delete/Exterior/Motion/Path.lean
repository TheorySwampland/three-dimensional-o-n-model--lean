module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Energy

/-! At a fixed positive time, it suffices to vary the exterior label
inside each finite energy band. The terminal map already takes the
union of these bands onto a dense set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Mixing (borel Priced Tested)
open Detection.Positive.Cross (Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {ι : Type*} {l : Filter ι} {P : Fiber} [CompleteSpace P.E]
    {r p : ι → ℕ} {C : Frame P l} {T : P.E →L[ℝ] P.E}
    {η : Type*} [Fintype η] {c δ M L : ℝ}
open Selection.Threshold (band)
open Detection.Mixing (RegularHeat)
variable {S : Motion P} {t : ℝ}

/-- The initial condition has a fixed physical norm. Only finite energy
labels appear. The terminal scalar uses the actual two-probe sample. -/
def Paths (η : Type*) [Fintype η] (ν : Measure E) (C : Frame P l)
    (S : Motion P) (r p : ι → ℕ) (t c δ M : ℝ) : Prop :=
  ∀ X : ι → Observable, ∀ U > (0:ℝ), Priced l r X U →
    ∀ L : ℝ, ∀ x ∈ band P.heat L, ∃ G : List (E × η) → ℝ → ℝ,
      Variation l ν X r c δ M ‖S.initial x‖ G ∧
      Endpoint C p X (S.terminal (2*t) x) (G [] 1)

theorem Paths.moves (h : Paths η ν C S r p t c δ M) (ht : Current.BoundedTwist)
    (hh : RegularHeat P) (h₀ : 0 < t) (hr : ∀ᶠ i in l, 2 ≤ r i)
    (hp : ∀ᶠ i in l, 8*r i < p i) :
    Moves η ν C (S.terminal t) r p c δ M := by
  refine ⟨_,S.test_dense hh h₀,?_⟩
  rintro X U hu hx _ ⟨x,⟨d,hd⟩,rfl⟩
  obtain ⟨G,hG,he⟩ := h _ _ hu hx d x hd
  refine ⟨G,?_,he.limit ht hr hp hu hx⟩
  rwa [S.test_norm h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
