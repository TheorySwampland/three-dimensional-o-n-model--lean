module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Rest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Monic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Every vector of energy three is the low part of a finite table in a small
ball. The tables of all scales are the images of this one under dilation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Space Band Eigen Word flow vector lift dense_lift vector_eq_state)
open Stress.Insertion.Radial.Mirror (GapAbove gap_above)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut cut_mem cut_norm)
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ}

theorem states_dense (s : System Q Δ) :
    Dense (((Clean (Inner 0 1)).map (Table.state (normalizedKernel Q) Δ) :
      Submodule ℝ (space Q Δ)) : Set (space Q Δ)) := by
  refine (dense_lift (magneticExtension (normalizedKernel Q)) Δ).mono ?_
  rintro _ ⟨p,rfl⟩
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | single a c =>
    have h : lift (magneticExtension (normalizedKernel Q)) Δ (.single a c) =
        c • vector (magneticExtension (normalizedKernel Q)) Δ a := by
      rw [vector,← map_smul,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [h]
    refine Submodule.smul_mem _ _ ?_
    have hin : ∀ k, a.point k ∈ Inner (0 : Point 2) 1 := fun k => ⟨a.nonzero k,by
      rw [sub_zero]
      exact a.inside k⟩
    refine ⟨monic a.label a.point,clean_monic a.label a.distinct hin,?_⟩
    obtain ⟨w,e,hw,hi,he⟩ := monic_word a.label a.distinct
    rw [hw,vector_eq_state,← state_enum s.geometry.conformal (e := e) (fun v hv => ?_) hi]
    · simp only [he]
    · obtain ⟨k,hk⟩ := e.surjective ⟨v,hv⟩
      have := he k
      rw [hk] at this
      change v = _ at this
      rw [this]
      exact hin k

/-- A finite table with a given low part. -/
theorem exists_table (s : System Q Δ) {v : space Q Δ}
    (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) :
    ∃ W ∈ Clean (Inner 0 unit), cut s.geometry.conformal s.geometry.bounded 3
      (Table.state (normalizedKernel Q) Δ W) = v := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let E := cut hc hb 3
  let A : Submodule ℝ (space Q Δ) := (Clean (Inner 0 1)).map (Table.state (normalizedKernel Q) Δ)
  let V := A.map E.toLinearMap
  have hV : V ≤ Band G Δ 3 := by
    rintro _ ⟨x,_,rfl⟩
    exact cut_mem hc hb 3 x
  have _ := s.finite 3
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le hV
  have hclosed : IsClosed (V : Set (space Q Δ)) := V.isClosed_of_finiteDimensional
  have hfix : ∀ {w}, w ∈ Band G Δ 3 → E w = w := fun hw => by
    let _ : CompleteSpace ↥(Band G Δ 3) := (Thermal.Infrared.Spin.closed_band hc hb 3).completeSpace_coe
    exact Submodule.starProjection_eq_self_iff.mpr hw
  let v' : space Q Δ := (unit^(3:ℝ))⁻¹ • v
  have hv' : v' ∈ Band G Δ 3 := Submodule.smul_mem _ _ hv.band
  have hmem : v' ∈ V := by
    have h₁ : E v' ∈ closure (E '' (A : Set (space Q Δ))) :=
      image_closure_subset_closure_image E.continuous ⟨v',(states_dense s) v',rfl⟩
    rw [hfix hv'] at h₁
    exact hclosed.closure_subset_iff.mpr (Set.Subset.rfl : (E '' (A : Set (space Q Δ))) ⊆ V) h₁
  obtain ⟨_,⟨W,hW,rfl⟩,hWv⟩ := hmem
  have hu : UnitRadius unit := ⟨unit_pos,by unfold unit; norm_num⟩
  refine ⟨stretch Δ unit W,by simpa only [mul_one] using clean_stretch unit_pos hW,?_⟩
  rw [state_stretch hc hb hu hW,cut_flow hc hb hu]
  change flow G Δ unit (E (Table.state (normalizedKernel Q) Δ W)) = v
  rw [show E (Table.state (normalizedKernel Q) Δ W) = v' from hWv,map_smul,hv unit hu,
    inv_smul_smul₀ (Real.rpow_pos_of_pos unit_pos _).ne']

/-- The high part of a table with a low part of energy three. -/
theorem high_flow (s : System Q Δ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : GapAbove (magneticExtension (normalizedKernel Q)) Δ δ) {v x : space Q Δ}
    (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (hx : cut s.geometry.conformal s.geometry.bounded 3 x = v) {t : ℝ} (ht : UnitRadius t) :
    ‖flow (magneticExtension (normalizedKernel Q)) Δ t x - t^(3:ℝ) • v‖ ≤ t^(3+δ) * (2*‖x‖) := by
  have h := flow_tail s.geometry.conformal s.geometry.bounded hδ hgap ht x
  rwa [cut_flow s.geometry.conformal s.geometry.bounded ht,hx,hv t ht] at h

theorem falls_table (s : System Q Δ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : GapAbove (magneticExtension (normalizedKernel Q)) Δ δ) {v : space Q Δ}
    (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) {W : Table}
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v) :
    Falls Q Δ 3 0 (3*‖Table.state (normalizedKernel Q) Δ W‖) W := by
  intro t _ ht
  let x := Table.state (normalizedKernel Q) Δ W
  have h₁ := high_flow s hδ hgap hv hx ht
  have h₂ : ‖v‖ ≤ ‖x‖ := by
    rw [← hx]
    exact cut_norm _ _ 3 x
  have hp : 0 ≤ t^(3:ℝ) := Real.rpow_nonneg ht.1.le _
  have h₃ : t^(3+δ) ≤ t^(3:ℝ) := Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
  have h₄ := norm_add_le (flow (magneticExtension (normalizedKernel Q)) Δ t x - t^(3:ℝ) • v) (t^(3:ℝ) • v)
  rw [sub_add_cancel,norm_smul,Real.norm_of_nonneg hp] at h₄
  have h₅ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ 2*‖x‖ by positivity)
  have h₆ := mul_le_mul_of_nonneg_left h₂ hp
  change _ ≤ t^(3:ℝ) * (3*‖x‖)
  linarith only [h₁,h₄,h₅,h₆]

/-- Two tables of different scales with the same low part. -/
theorem falls_difference (s : System Q Δ) {δ : ℝ} (hδ : 0 < δ)
    (hgap : GapAbove (magneticExtension (normalizedKernel Q)) Δ δ) {v : space Q Δ}
    (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v) {W : Table} (hW : W ∈ Clean (Inner 0 1))
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v)
    {l : ℝ} (hl : UnitRadius l) :
    Falls Q Δ (3+δ) 0 (4*‖Table.state (normalizedKernel Q) Δ W‖) (W - (l^(3:ℝ))⁻¹ • stretch Δ l W) := by
  intro t _ ht
  let G := magneticExtension (normalizedKernel Q)
  let x := Table.state (normalizedKernel Q) Δ W
  have hlp : 0 < l^(3:ℝ) := Real.rpow_pos_of_pos hl.1 _
  have he : flow G Δ t (Table.state (normalizedKernel Q) Δ (W - (l^(3:ℝ))⁻¹ • stretch Δ l W)) =
      (flow G Δ t x - t^(3:ℝ) • v) - (l^(3:ℝ))⁻¹ • (flow G Δ (t*l) x - (t*l)^(3:ℝ) • v) := by
    rw [map_sub,map_smul,state_stretch s.geometry.conformal s.geometry.bounded hl hW,map_sub,map_smul,
      Stress.Insertion.Radial.flow_mul s.geometry.conformal s.geometry.bounded ht hl,smul_sub,smul_smul,
      Real.mul_rpow ht.1.le hl.1.le,mul_comm (t^(3:ℝ)),inv_mul_cancel_left₀ hlp.ne']
    abel
  rw [he]
  have h₁ := high_flow s hδ hgap hv hx ht
  have h₂ := high_flow s hδ hgap hv hx (ht.mul hl)
  have h₃ : (l^(3:ℝ))⁻¹ * ((t*l)^(3+δ) * (2*‖x‖)) ≤ t^(3+δ) * (2*‖x‖) := by
    have h₄ : l^δ ≤ 1 := Real.rpow_le_one hl.1.le hl.2 hδ.le
    have h₅ : (l^(3:ℝ))⁻¹ * ((t*l)^(3+δ) * (2*‖x‖)) = l^δ * (t^(3+δ) * (2*‖x‖)) := by
      rw [Real.mul_rpow ht.1.le hl.1.le,Real.rpow_add hl.1]
      field_simp
    rw [h₅]
    exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg ht.1.le _) (by positivity)) h₄
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hlp).le]
  have h₆ := mul_le_mul_of_nonneg_left h₂ (inv_pos.mpr hlp).le
  change _ ≤ t^(3+δ) * (4*‖x‖)
  linarith only [h₁,h₃,h₆]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
