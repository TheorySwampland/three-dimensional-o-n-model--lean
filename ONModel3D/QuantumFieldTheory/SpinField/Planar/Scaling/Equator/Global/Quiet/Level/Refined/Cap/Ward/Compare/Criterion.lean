module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Initial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! For the two real rows it suffices to test the unit ball at fixed
integer spin. The exceptional scalar and higher conserved sectors
are separated from the strict twist inequality. -/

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
open Stress.Insertion.Radial (angles angular_positive)
variable {d : ℝ} {m : ℕ} {u : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}

abbrev Label (s : Radial.System Q Δ) (m : ℕ) (v : Primary K₁ Δ d) : Prop :=
  (angles s.geometry.conformal s.geometry.bounded d).C v = ((m:ℝ)*(m+1)) • v

structure Criterion (s : Radial.System Q Δ) (U : Submodule ℝ E) (w η : ℝ → E) : Prop where
  low : ∀ d : ℝ, d ≤ 1 → ∀ v : Primary K₁ Δ d, v.val ∈ U → ‖v‖ ≤ 1 →
    (angles s.geometry.conformal s.geometry.bounded d).C v = 0 →
    ∀ t ∈ interval, ⟪w t,v.val⟫ = 0 ∧ ⟪η t,v.val⟫ = 0
  constant : ∀ (d : ℝ) (m : ℕ), 1 ≤ d-m →
    ∀ v : Primary K₁ Δ d, v.val ∈ U → ‖v‖ ≤ 1 → Label s m v →
    ∀ t ∈ interval, ⟪w t,v.val⟫ = ⟪w 0,v.val⟫ ∧ ⟪η t,v.val⟫ = 0
  strict : ∀ (d : ℝ) (m : ℕ), 1 < d-m →
    ∀ v : Primary K₁ Δ d, v.val ∈ U → ‖v‖ ≤ 1 → Label s m v → ⟪w 0,v.val⟫ = 0
  higher : ∀ (d : ℝ) (m : ℕ), 3 ≤ m → d = (m:ℝ)+1 →
    ∀ v ∈ Spin.allowed s U d, ‖v‖ ≤ 1 → Label s m v → ⟪w 0,v.val⟫ = 0

theorem labelled_smul (h : Label s m u) (k : ℝ) : Label s m (k • u) := by
  unfold Label at h ⊢
  rw [← Spin.casimir_apply,map_smul,Spin.casimir_apply,h,smul_comm]

theorem bound (h : Label s m u) (hu : u ≠ 0) (hm : m ≠ 0) : 1 ≤ d-m := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hd := Conserved.bound _ (angular_positive s.geometry.conformal s.geometry.bounded d) hu hp h
  linarith only [hd]

theorem test (h : Criterion s U w η) (hu : u ≠ 0) (hx : u.val ∈ U)
    (hn : ‖u‖ ≤ 1) (hm : Label s m u) :
    ∀ t ∈ interval, ⟪w t,u.val⟫ = ⟪w 0,u.val⟫ ∧ ⟪η t,u.val⟫ = 0 := by
  by_cases ht : 1 ≤ d-m
  · exact h.constant d m ht u hx hn hm
  have hz : m = 0 := Classical.byContradiction fun hg => ht (bound s hm hu hg)
  subst m
  rw [Nat.cast_zero,sub_zero] at ht
  have he := h.low d (le_of_not_ge ht) u hx hn (by simpa [Label] using hm)
  intro t hit
  exact ⟨(he t hit).1.trans (he 0 zero_mem).1.symm,(he t hit).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
