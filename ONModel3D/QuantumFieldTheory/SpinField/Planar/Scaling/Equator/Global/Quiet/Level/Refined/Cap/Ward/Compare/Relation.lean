module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Descendant.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Exterior.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two real rows are tested together on the same short interval.
One set of conditions records the spatial and temporal generators
on each finite energy band of the magnetic sector. -/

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
open scoped Topology RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ a p : ℝ} (s : Radial.System Q Δ) (j : Vertex.Joint Q)
    {x v : space Q Δ} {U : Submodule ℝ (space Q Δ)}
    {w η : ℝ → space Q Δ}
local notation "K₁" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => space Q Δ
variable {R : Spacing} {b : space Q Δ}
open Stress.Insertion.Radial (flow)

def defect (R : Spacing) (ha : Regular a) (i : Fin 3) (x v : E) :=
  ⟪x,raised K₁ Δ ha.radius i v⟫ - Exterior.coefficient 1 R i * ⟪x,lowered K₁ Δ ha.radius i v⟫

def interval := Ioo (-1:ℝ) 1

theorem zero_mem : (0:ℝ) ∈ interval := ⟨neg_one_lt_zero,zero_lt_one⟩

def clip (t : ℝ) := if t ∈ interval then t else 0

theorem clip_mem (t : ℝ) : clip t ∈ interval := by
  unfold clip
  split
  · assumption
  exact zero_mem

theorem clip_eq {t : ℝ} (ht : t ∈ interval) : clip t = t := ite_eq_left ht

structure Equations (U : Submodule ℝ E) (R : Spacing) (ha : Regular a) (w η : ℝ → E) : Prop where
  space : ∀ i : Fin 3, i ≠ 0 → ∀ t ∈ interval, ∀ p, ∀ v ∈ U, v ∈ Band K₁ Δ p →
    defect R ha i (w t) v = 0 ∧ defect R ha i (η t) v = 0
  time : ∀ p, ∀ v ∈ U, v ∈ Band K₁ Δ p →
    (∀ t ∈ interval, ⟪w t,flow K₁ Δ a v⟫ = ⟪w 0,flow K₁ Δ a v⟫ ∧
      ⟪η t,flow K₁ Δ a v⟫ = 0) →
    ∀ t ∈ interval, defect R ha 0 (w t) v = 0 ∧ defect R ha 0 (η t) v = 0

def joined (w η : ℝ → E) (b : E) (t : ℝ) :=
  if t ∈ interval then w t - b else η (clip (t-2))

theorem left {t : ℝ} (ht : t ∈ interval) : joined w η b t = w t - b := ite_eq_left ht

theorem right {t : ℝ} (ht : t ∈ interval) : joined w η b (t+2) = η t := by
  have h : t+2 ∉ interval := fun hx => by linarith only [ht.1,hx.2]
  rw [joined,ite_eq_right h,add_sub_cancel_right,clip_eq ht]

theorem joined_mem (hw : ∀ t ∈ interval, w t ∈ U ∧ η t ∈ U) (hb : b ∈ U) :
    ∀ t, joined w η b t ∈ U := by
  intro t
  unfold joined
  split
  · exact U.sub_mem (hw _ ‹_›).1 hb
  exact (hw _ (clip_mem _)).2

theorem fixed {v : E} (h : ∀ t, ⟪joined w η b t,v⟫ = 0) :
    ∀ t ∈ interval, ⟪w t,v⟫ = ⟪w 0,v⟫ ∧ ⟪η t,v⟫ = 0 := by
  have he (u) (hu : u ∈ interval) : ⟪w u,v⟫ = ⟪b,v⟫ := by
    have hv := h u
    rwa [left hu,inner_sub_left,sub_eq_zero] at hv
  intro t ht
  exact ⟨(he t ht).trans (he 0 zero_mem).symm,by rw [← right (w := w) (η := η) (b := b) ht,h]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
