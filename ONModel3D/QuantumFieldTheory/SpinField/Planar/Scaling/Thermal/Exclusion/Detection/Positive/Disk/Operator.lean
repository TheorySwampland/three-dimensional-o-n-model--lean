module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Preserve

/-! A physical order-preserving operator gives positive pairing
limits on actual nonnegative cell insertions in its common frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Cone

open Cross.Plane (State)
open Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Mixing (PositivePlane Projection)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge}
  {v w : ι → State} {F : Frame P l} {x y : P.E}

theorem Realizes.projection (hv : Realizes F v x) :
    Projection F (fun i => Cross.Plane.embed (v i)) x :=
  fun z => Cross.inner_move (F.product x z) hv (F.norm z)

theorem Realizes.positive [l.NeBot] (hv : Realizes F v x)
    (hc : PositivePlane F) (ho : Mixing.Order P χ) (hp : ∀ᶠ i in l, Split.Light (v i)) :
    x ∈ P.positive :=
  Cone.positive hc ho hv.projection (hv.norm.eventually_le_const (lt_add_one _)) hp

variable [CompleteSpace P.E]

/-- Strong realization of a physical order-preserving operator
and its adjoint by the same signed lattice operator. -/
structure Acts (F : Frame P l) (Y : ι → State →L[ℝ] State) (A : P.E →L[ℝ] P.E) : Prop where
  forward : ∀ v x, Realizes F v x → Realizes F (fun i => Y i (v i)) (A x)
  back : ∀ v x, Realizes F v x → Realizes F (fun i => adjoint (Y i) (v i)) (adjoint A x)
  cone : ∀ x ∈ P.positive, A x ∈ P.positive

variable {Y : ι → State →L[ℝ] State} {A : P.E →L[ℝ] P.E}

theorem Acts.transfer [l.NeBot] (ha : Acts F Y A) (hc : PositivePlane F) (ho : Mixing.Order P χ)
    (hv : Member F v) (hw : Member F w)
    (hp : ∀ᶠ i in l, Split.Light (v i)) (hq : ∀ᶠ i in l, Split.Light (w i)) :
    ∃ r ≥ (0:ℝ), Tendsto (fun i => ⟪v i,Y i (w i)⟫_ℝ) l (𝓝 r) := by
  obtain ⟨x,hx⟩ := hv
  obtain ⟨y,hy⟩ := hw
  refine ⟨_,?_,hx.pair (ha.forward _ _ hy)⟩
  exact (ho.dual _).mp (hx.positive hc ho hp) _ (ha.cone _ (hy.positive hc ho hq))

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
