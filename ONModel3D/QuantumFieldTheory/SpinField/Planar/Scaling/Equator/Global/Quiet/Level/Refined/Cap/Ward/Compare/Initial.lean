module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Column.Choice

/-! The two initial rows have one common real primary coefficient.
Only even axial tests enter the exclusions at the initial time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare

open Critical Filter Set
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Field.Plane
open Uniqueness.Rank.Radial.Wall.Read (space)
open Stress.Insertion.Radial (Good Eigen Primary state Regular Band raised lowered flow
  transverse_bound band_mono band_lowers band_invariant Lowers lowered_adjoint flow_symm)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ
variable {R : Spacing} {b : space Q Δ}
open Stress.Insertion.Radial (flow)

open Stress.Insertion.Radial (angles)
local notation "A" => angles s.geometry.conformal s.geometry.bounded 3

structure Initial (s : Radial.System Q Δ) (U : Submodule ℝ E) (w η : ℝ → E) : Prop where
  inside : ∀ t ∈ interval, w t ∈ U ∧ η t ∈ U
  symmetry : Column.Symmetric U (w 0)
  primary : ∀ t ∈ interval, ∀ d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
    ⟪w t,v.val⟫ = ⟪w 0,v.val⟫ ∧ ⟪η t,v.val⟫ = 0
  away : ∀ d, d ≠ 3 → ∀ v ∈ Spin.allowed s U d, ⟪w 0,v.val⟫ = 0
  scalar : ∀ v ∈ Spin.axial U 3, (angles s.geometry.conformal s.geometry.bounded 3).C v = 0 →
    ⟪w 0,v.val⟫ = 0

include j in
theorem choose (h : Initial s U w η) (hU : Spin.Rotations U)
    {r : Spacing} (hr : r.val + 1 ≤ R.val) :
    ∃ T : Component Q Δ, T.vector ∈ U ∧ T.Shear ∧
      ∀ t ∈ interval, ∀ d, ∀ v : Primary K₁ Δ d, v.val ∈ U →
        ⟪w t,v.val⟫ = ⟪Port.column T 0 1 r R,v.val⟫ ∧ ⟪η t,v.val⟫ = 0 := by
  let f := w ∘ clip
  have he : f 0 = w 0 := congrArg w (clip_eq zero_mem)
  have ht : ∀ t d, ∀ v : Primary K₁ Δ d, v.val ∈ U → ⟪f t,v.val⟫ = ⟪f 0,v.val⟫ := by
    rw [he]
    exact fun t d v hv => (h.primary _ (clip_mem t) d v hv).1
  obtain ⟨T,hv,hs,hc⟩ := Column.pick_shear s j hU (w := f)
    (by rw [he]; exact h.symmetry) ht (by rw [he]; exact h.away)
    (by rw [he]; exact h.scalar) 0 one_pos hr
  refine ⟨T,hv,hs,fun t hu d u hx => ?_⟩
  have h₁ := hc t d u hx
  change ⟪w (clip t),u.val⟫ = _ at h₁
  rw [clip_eq hu] at h₁
  exact ⟨h₁,(h.primary t hu d u hx).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
