module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair.Space

/-! The band lowering equation restricts to the two-point sector.
Strict positivity of the heat operator removes the auxiliary compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair

open Critical Critical.Interaction Filter MeasureTheory Stress
open QFTInfra.CFT QFTInfra.Foundation
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (emptyWord vacuum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ p t : ℝ} {x y : Magnetic K Δ}
    {n : ℕ} {z : Config 2 n} {i : Fin 3}

def centered (K : Kernel 2) (Δ : ℝ) : Submodule ℝ (Magnetic K Δ) where
  carrier := {u | u ∈ space K Δ ∧ ⟪u,vacuum K Δ⟫_ℝ = 0}
  zero_mem' := ⟨(space K Δ).zero_mem,inner_zero_left _⟩
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    exact ⟨(space K Δ).add_mem ha hb,by rw [inner_add_left,ha',hb',zero_add]⟩
  smul_mem' := by
    rintro c u ⟨hu,hu'⟩
    exact ⟨(space K Δ).smul_mem c hu,by rw [real_inner_smul_left,hu',mul_zero]⟩

theorem mem_iff : x ∈ centered K Δ ↔ x ∈ space K Δ ∧ ⟪x,vacuum K Δ⟫_ℝ = 0 := Iff.rfl

theorem centered_closed (K : Kernel 2) (Δ : ℝ) :
    IsClosed (centered K Δ : Set (Magnetic K Δ)) :=
  (closed K Δ).inter (isClosed_eq (continuous_id.inner continuous_const) continuous_const)

theorem flow_centered (h : Dose.Leg.Geometry K Δ) (ht : UnitRadius t)
    (hx : x ∈ centered K Δ) : flow (magneticExtension K) Δ t x ∈ centered K Δ := by
  obtain ⟨hu,hv⟩ := mem_iff.mp hx
  exact ⟨flow_mem h ht hu,by
    rw [flow_symm h.conformal h.bounded ht,Dose.Neutral.Dipole.flow_vacuum h ht,hv]⟩

theorem spatial_centered (h : Dose.Leg.Geometry K Δ) {Q : Tensor} (hQ : Q.transpose * Q = 1)
    (hx : x ∈ centered K Δ) : Radial.spatial (magneticExtension K) Δ Q x ∈ centered K Δ := by
  obtain ⟨hu,hv⟩ := mem_iff.mp hx
  have he : Radial.spatial (magneticExtension K) Δ Q (vacuum K Δ) = vacuum K Δ := by
    have hi : Q.mulVec ∘ emptyWord.point = emptyWord.point := by funext j; exact Fin.elim0 j
    rw [vacuum,vector_eq_state,spatial_state h.conformal hQ _ emptyWord.good,hi]
  refine ⟨spatial_mem h hQ hu,?_⟩
  exact (congrArg (fun v => ⟪Radial.spatial (magneticExtension K) Δ Q x,v⟫_ℝ)
    he.symm).trans ((spatial_inner h.conformal hQ x _).trans hv)

theorem of_flow_mem (h : Dose.Leg.Geometry K Δ) (ht : UnitRadius t)
    (hx : flow (magneticExtension K) Δ t x ∈ space K Δ) : x ∈ space K Δ := by
  let V := space K Δ
  let _ : CompleteSpace ↥V := (closed K Δ).completeSpace_coe
  have hp := V.starProjection_apply_mem x
  let w := x - V.starProjection x
  have hw : flow (magneticExtension K) Δ t w ∈ V := by
    rw [show w = x - V.starProjection x from rfl,map_sub]
    exact V.sub_mem hx (flow_mem h ht hp)
  have hz : w = 0 := by
    by_contra hn
    have hs := Dose.Sphere.strict h.conformal h.bounded
      (neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)) hn
    rw [neg_neg,Real.exp_log ht.1,real_inner_comm] at hs
    exact hs.ne' (V.sub_starProjection_mem_orthogonal x _ hw)
  exact (sub_eq_zero.mp hz).symm ▸ hp

theorem lower (h : Dose.Leg.Geometry K Δ) (hx : x ∈ centered K Δ)
    (hy : Lowers i x y) : y ∈ centered K Δ := by
  obtain ⟨t,ht⟩ := exists_regular
  have he : lowered (magneticExtension K) Δ ht.radius i x =
      t • flow (magneticExtension K) Δ t y := by
    apply inner_lift_ext
    intro f
    rw [lowered_adjoint h.conformal h.bounded (transverse_bound h.conformal h.bounded) ht,
      (hy.flow h.conformal h.bounded ht.radius) f]
    rfl
  have hl := lowered_mem h ht (mem_iff.mp hx).1 i
  rw [he] at hl
  refine ⟨of_flow_mem h ht.radius ?_,Dose.Neutral.Dipole.lower_vacuum hy⟩
  simpa only [inv_smul_smul₀ ht.radius.1.ne'] using (space K Δ).smul_mem t⁻¹ hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair
end
