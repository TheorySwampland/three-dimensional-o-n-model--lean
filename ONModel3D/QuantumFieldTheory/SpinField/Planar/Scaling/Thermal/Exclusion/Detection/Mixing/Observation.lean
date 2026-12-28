module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Heat

/-! On a plane with a common realization of the radial space, the
diagonal norm and a single scalar test determine all mixed readings.
Only the first plane is used for positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Wall (Observable)
open Selection.Threshold (Fiber)
open Positive.Cross (Space Frame wave inner_move)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {χ : P.Charge} {C : Frame P l}
    {p r : ι → ℕ} {X W : ι → Observable} {x w : P.E}

structure Observed (C : Frame P l) (X : ι → Observable) (p : ι → ℕ) (x : P.E) : Prop where
  norm : Tendsto (fun i => ‖wave (p i) (X i)‖) l (𝓝 ‖x‖)
  test : Tendsto (fun i => ⟪wave (p i) (X i), C.lift i x⟫_ℝ) l (𝓝 (‖x‖^2))

theorem Observed.strong (h : Observed C X p x) :
    Tendsto (fun i => dist (wave (p i) (X i)) (C.lift i x)) l (𝓝 0) :=
  C.strong x h.norm h.test

theorem Observed.limit (h : Observed C X p x) {z : ι → Space} {y : P.E}
    (hz : Tendsto (fun i => dist (z i) (C.lift i y)) l (𝓝 0)) :
    Tendsto (fun i => ⟪wave (p i) (X i),z i⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) := by
  have h₁ := inner_move (C.product x y) h.strong (C.norm y)
  have h₂ : Tendsto (fun i => ⟪C.lift i y,wave (p i) (X i)⟫_ℝ) l (𝓝 ⟪x,y⟫_ℝ) :=
    h₁.congr fun _ => real_inner_comm ..
  exact (inner_move h₂ hz h.norm).congr fun _ => real_inner_comm ..

theorem Observed.mixed (hx : Observed C X p x) (hw : Observed C W p w)
    (hs : ∀ᶠ i in l, DependsOn (X i) (box (p i) : Set Site))
    (ht : ∀ᶠ i in l, DependsOn (W i) (box (p i) : Set Site)) :
    Tendsto (fun i => reflection (X i) (W i) (p i)) l (𝓝 ⟪x,w⟫_ℝ) := by
  refine (hx.limit hw.strong).congr' ?_
  filter_upwards [hs,ht] with i hi hj
  exact (Positive.Cross.mirror (below_plane hi le_rfl) (below_plane hj le_rfl)).symm

theorem Observed.pairing (hx : Observed C X p x) (hw : Observed C W p w)
    (hs : ∀ᶠ i in l, DependsOn (X i) (box (p i) : Set Site))
    (ht : ∀ᶠ i in l, DependsOn (W i) (box (p i) : Set Site)) :
    Pairing P l X W p x w :=
  ⟨hx.mixed hx hs hs,hx.mixed hw hs ht,hw.mixed hw ht ht⟩

def PositivePlane (C : Frame P l) : Prop :=
  ∀ y ∈ P.positive, ∃ z : ι → Space, (∀ᶠ i in l, 0 ≤ᵐ[vacuum] ⇑(z i)) ∧
    Tendsto (fun i => dist (z i) (C.lift i y)) l (𝓝 0)

theorem PositivePlane.cone [l.NeBot] (hC : PositivePlane C) (ho : Order P χ)
    (hx : Observed C X p x) (hw : Observed C W p w)
    (h : ∀ i, Portion (X i) (r i) (W i)) :
    w ∈ P.positive ∧ x - w ∈ P.positive := by
  have h₁ (y : P.E) (hy : y ∈ P.positive) :
      0 ≤ ⟪w,y⟫_ℝ ∧ ⟪w,y⟫_ℝ ≤ ⟪x,y⟫_ℝ := by
    obtain ⟨z,hz,ht⟩ := hC y hy
    have he := hz.mono fun i hi => (h i).plane_order (p i) hi
    exact ⟨ge_of_tendsto (hw.limit ht) (he.mono fun _ hi => hi.1),
      le_of_tendsto_of_tendsto (hw.limit ht) (hx.limit ht) (he.mono fun _ hi => hi.2)⟩
  refine ⟨(ho.dual _).mpr fun y hy => (h₁ y hy).1,(ho.dual _).mpr fun y hy => ?_⟩
  rw [inner_sub_left]
  exact sub_nonneg.mpr (h₁ y hy).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
