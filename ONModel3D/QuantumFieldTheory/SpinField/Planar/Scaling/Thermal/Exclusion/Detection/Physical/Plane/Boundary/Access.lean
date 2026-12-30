module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Remote

/-! The local zero test uses two real-plane properties. Order
places the projection of the signed multiplier in the magnetic
space. Exterior cyclicity upgrades vacuum tests to all pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary

open Filter MeasureTheory StatisticalMechanics
open Detection.Positive (square)
open Detection.Positive.Cross (Frame Space)
open Detection.Positive.Cross.Plane (State embed)
open Detection.Positive.Disk (origin extension)
open Detection.Positive.Disk.Split (Outside)
open Selection.Threshold (Fiber)
open Wall (vacuum)
open ContinuousLinearMap (adjoint)
open scoped Topology InnerProductSpace

local notation "Spin" => SpinConfiguration 2

variable {ι : Type*} {P : Fiber} {l : Filter ι} {U : Ultrafilter ι}
    {n d : ι → ℕ} {C : Frame P l} {X Y W : ι → Space} {Z : ι → Spin → ℝ}
    {F : Spin → ℝ} {v : Space} {A : State →L[ℝ] State}

open Detection.Positive (size)
open Detection.Mixing (pull PositivePlane Order Projection)
open Wall.Separation.Patch.Density (Represents physical_zero)
open Thermal.Dose.Transport.Physical.Sample (Strong)

structure Access (C : Frame P l) (n : ι → ℕ) : Prop where
  positive : PositivePlane C
  order : ∀ χ, Order P χ
  one : ∃ o ∈ P.magnetic, Represents C (fun _ _ => 1) o
  outside : ∀ a > (0:ℝ), ∃ hd : ∀ i, 1 ≤ size a (n i), Reaches C hd

theorem Access.pullback (h : Access C n) {κ : Type*} {g : κ → ι} {m : Filter κ}
    (hg : Tendsto g m l) : Access (pull C hg) (n ∘ g) := by
  obtain ⟨o,ho,v,hv,ht⟩ := h.one
  refine ⟨h.positive.pullback hg,h.order,⟨o,ho,v ∘ g,hg.eventually hv,ht.comp hg⟩,?_⟩
  intro a ha
  obtain ⟨hd,hx⟩ := h.outside _ ha
  exact ⟨_,hx.pullback hg⟩

variable [CompleteSpace P.E] {a : ℝ} {x y : P.E}

theorem Access.zero (h : Access C n) (hb : ∀ i σ, |Z i σ| ≤ 1)
    (hw : ∀ i, ‖W i‖ ≤ 1 ∧ ⇑(W i) =ᵐ[vacuum] Z i)
    (hz : ∀ z ∈ P.magnetic, Tendsto (fun i => ⟪W i,C.lift i z⟫_ℝ) l (𝓝 0)) :
    Projection C W 0 := by
  obtain ⟨o,ho,ht⟩ := h.one
  exact physical_zero h.positive h.order ho ht (fun i => (hw i).1)
    (fun i => (hw i).2.mono fun σ hi => (congrArg abs hi).trans_le (hb _ _)) hz

theorem Access.test (h : Access C n) (ha : 0 < a) (hm : ∀ i, Measurable (Z i))
    (hb : ∀ i σ, |Z i σ| ≤ 1)
    (hs : ∀ᶠ i in l, DependsOn (Z i) (square (size a (n i)) : Set Site))
    (hw : ∀ i, ‖W i‖ ≤ 1 ∧ ⇑(W i) =ᵐ[vacuum] Z i)
    (hz : ∀ z ∈ P.magnetic, Tendsto (fun i => ⟪W i,C.lift i z⟫_ℝ) l (𝓝 0))
    (hx : Strong C X x) (hy : Strong C Y y) :
    Tendsto (fun i => form (Z i) (X i) (Y i)) l (𝓝 0) := by
  obtain ⟨_,hh⟩ := h.outside _ ha
  exact hh.test hm hb hs hw (h.zero hb hw hz) hx hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Boundary
end
