module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Criterion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Extend the normalized spin tests by linearity, then isolate the
energy-three exception. Spin-one is already absent from the even
axial part. -/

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

private theorem normalize (hu : u ≠ 0) : ∃ k : ℝ, k ≠ 0 ∧ ‖k • u‖ ≤ 1 := by
  have hp := norm_pos_iff.mpr hu
  exact ⟨‖u‖⁻¹,(inv_pos.mpr hp).ne',by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']⟩

theorem all_primary (h : Criterion s U w η) (hU : Spin.Rotations U)
    (t : ℝ) (ht : t ∈ interval) (d : ℝ)
    (v : Primary K₁ Δ d) (hv : v.val ∈ U) :
    ⟪w t,v.val⟫ = ⟪w 0,v.val⟫ ∧ ⟪η t,v.val⟫ = 0 := by
  let L := (innerSL ℝ (w t-w 0)).toLinearMap.comp (Primary K₁ Δ d).subtype
  let M := (innerSL ℝ (η t)).toLinearMap.comp (Primary K₁ Δ d).subtype
  let V := L.ker ⊓ M.ker
  have he : Spin.slice U d ≤ V := by
    rw [← Spin.span_inside s hU d]
    refine Submodule.span_le.mpr ?_
    rintro x ⟨hx,m,hm⟩
    by_cases hn : x = 0
    · rw [hn]
      exact V.zero_mem
    obtain ⟨k,hk,hu⟩ := normalize hn
    apply (V.smul_mem_iff hk).mp
    have hh := test s h (smul_ne_zero hk hn) (U.smul_mem k hx) hu
      (labelled_smul s (m := m) hm k) t ht
    refine ⟨?_,hh.2⟩
    change ⟪w t-w 0,(k • x).val⟫ = 0
    rw [inner_sub_left,hh.1,sub_self]
  have hh : v ∈ V := he hv
  have h₁ : ⟪w t-w 0,v.val⟫ = 0 := hh.1
  rw [inner_sub_left,sub_eq_zero] at h₁
  exact ⟨h₁,hh.2⟩

theorem away (h : Criterion s U w η) (hd : d ≠ 3) (hu : u ∈ Spin.allowed s U d) :
    ⟪w 0,u.val⟫ = 0 := by
  obtain ⟨hx,hn,m,hm,hb⟩ := hu
  obtain ⟨k,hk,hy⟩ := normalize hn
  have ha := (Spin.axial U d).smul_mem k hx
  have hw := (Spin.mem_axial.mp ha).1
  have hl := labelled_smul s (m := m) hm k
  suffices he : ⟪w 0,(k • u).val⟫ = 0 by
    rw [Submodule.coe_smul_of_tower,real_inner_smul_right] at he
    exact (mul_eq_zero.mp he).resolve_left hk
  by_cases ht : 1 < d-m
  · exact h.strict d m ht _ hw hy hl
  rcases hb with rfl|⟨h₂,h₃⟩
  · rw [Nat.cast_zero,sub_zero] at ht
    exact (h.low _ (le_of_not_gt ht) _ hw hy (by simpa [Label] using hl) 0 zero_mem).1
  have he : d = (m:ℝ)+1 := by linarith only [ht,h₃]
  have hm₂ : m ≠ 2 := by
    rintro rfl
    norm_num at he
    exact hd he
  exact h.higher d m (by omega) he _ ⟨ha,smul_ne_zero hk hn,m,hl,Or.inr ⟨h₂,h₃⟩⟩ hy hl

theorem initial (h : Criterion s U w η) (hU : Spin.Rotations U)
    (hw : ∀ t ∈ interval, w t ∈ U ∧ η t ∈ U)
    (hs : Column.Symmetric U (w 0)) : Initial s U w η := by
  refine ⟨hw,hs,all_primary s h hU,fun _ hd _ hu => away s h hd hu,?_⟩
  intro v hv he
  by_cases hn : v = 0
  · rw [hn,Submodule.coe_zero,inner_zero_right]
  obtain ⟨k,hk,hy⟩ := normalize hn
  have hu := (Spin.mem_axial.mp ((Spin.axial U 3).smul_mem k hv)).1
  have hl : Label s 0 v := by simpa only [Label,Nat.cast_zero,zero_mul,zero_smul] using he
  have hh := h.strict 3 0 (by norm_num) _ hu hy (labelled_smul s hl k)
  rw [Submodule.coe_smul_of_tower,real_inner_smul_right] at hh
  exact (mul_eq_zero.mp hh).resolve_left hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Compare
end
