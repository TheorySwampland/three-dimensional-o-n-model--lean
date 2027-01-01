module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Relation
import Mathlib.Tactic.Ring

/-! On a zero band the heated readings are constant in time. This
activates the time equation on that band. The two rows therefore
ascend together. -/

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
open Conserved.Visibility (monochrome)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ
variable {R : Spacing} {b : space Q Δ}
open Stress.Insertion.Radial (flow)

variable {ha : Regular a}

private theorem subtract {i : Fin 3} (h₁ : defect R ha i x v = 0) (h₂ : defect R ha i b v = 0) :
    defect R ha i (x-b) v = 0 := by
  have h : defect R ha i (x-b) v = defect R ha i x v - defect R ha i b v := by
    simp only [defect,inner_sub_left]
    ring
  rw [h,h₁,h₂,sub_zero]

include s in
theorem step (h : Equations U R ha w η) (hb : ∀ i v, defect R ha i b v = 0)
    (hz : Descendant.Vanishes (joined w η b) p)
    (i : Fin 3) (t : ℝ) (hv : v ∈ U) (hp : v ∈ Band K₁ Δ p) :
    defect R ha i (joined w η b t) v = 0 := by
  have he : ∀ u ∈ interval, defect R ha i (w u) v = 0 ∧ defect R ha i (η u) v = 0 := by
    by_cases hi : i = 0
    · subst i
      apply h.time p v hv hp
      exact fixed (fun u => hz u _ (band_invariant s.geometry.conformal s.geometry.bounded
        ha.radius p v hp))
    exact fun u hu => h.space i hi u hu p v hv hp
  unfold joined
  split
  · exact subtract (he _ ‹_›).1 (hb i v)
  exact (he _ (clip_mem _)).2

include s in
theorem ascent (hU : Descendant.Heat U) (hm : U = monochrome Q Δ)
    (hw : ∀ t ∈ interval, w t ∈ U ∧ η t ∈ U) (hv : b ∈ U)
    (h : Equations U R ha w η) (hb : ∀ i v, defect R ha i b v = 0) :
    Descendant.Ascends (joined w η b) ha := by
  intro p hp i t v hz
  refine restrict_equation s hU hm ha i (joined_mem hw hv t) (Exterior.coefficient 1 R i)
    (hp t) ?_ hz
  exact fun _ hx hy => sub_eq_zero.mp (step s h hb hp i t hx hy)

include s in
theorem agree (hU : Descendant.Heat U) (hm : U = monochrome Q Δ)
    (hw : ∀ t ∈ interval, w t ∈ U ∧ η t ∈ U) (hv : b ∈ U)
    (h : Equations U R ha w η) (hb : ∀ i v, defect R ha i b v = 0)
    (hz : ∀ t ∈ interval, ∀ d, ∀ u : Primary K₁ Δ d, u.val ∈ U →
      ⟪w t,u.val⟫ = ⟪b,u.val⟫ ∧ ⟪η t,u.val⟫ = 0) :
    ∀ t ∈ interval, w t = b ∧ η t = 0 := by
  have hh : Descendant.PrimaryZero U (joined w η b) := by
    intro t d u hu
    unfold joined
    split
    · rw [inner_sub_left,(hz _ ‹_› d u hu).1,sub_self]
    exact (hz _ (clip_mem _) d u hu).2
  have he := Descendant.zero s hU (joined_mem hw hv) hh ha (ascent s hU hm hw hv h hb)
  intro t ht
  have h₁ := he t
  have h₂ := he (t+2)
  rw [left ht,sub_eq_zero] at h₁
  rw [right ht] at h₂
  exact ⟨h₁,h₂⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
