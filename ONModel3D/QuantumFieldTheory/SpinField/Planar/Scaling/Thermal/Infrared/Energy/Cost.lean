module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy.Test

/-! The error for a finite test on a narrow energy slice costs the
squared norm of that slice, uniformly over all lower endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy

open QFTInfra.CFT QFTInfra.Foundation Stress Stress.Geometry Stress.Insertion
open Stress.Insertion.Radial Filter MeasureTheory Matrix
open Trigonometric (Equivariant)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit align)
open Crossing.Mobius (point)
open scoped InnerProductSpace Topology

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ p a b t : ℝ}
    {W : Submodule ℝ (Space G Δ)} {F : Point 2 → Space G Δ}
    {x y : Space G Δ} {Q : Tensor}
variable {e δ ε : ℝ} {ι : Type*} {s : Finset ι} {d r : ι → ℝ} {z : ι → ℂ}

variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

include hc in
theorem uniform (h : Equivariant F) {v : Point 2} (hv : radius v = 1) :
    ‖F v‖ = ‖F unitAxis‖ := by
  obtain ⟨Q,hQ,he,_⟩ := align (axis_unit.trans hv.symm)
  have hh := h.inner hc hQ axis_unit axis_unit
  rw [he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

theorem approx (h : Equivariant F) (ht : UnitRadius t) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : 1 - (t^δ)^2 ≤ ε^2)
    {v : Point 2} (hv : radius v = 1) :
    let U := piece hc hb a (a+δ) F
    |⟪U unitAxis,flow G Δ t (U v)⟫_ℝ - t^(a+δ) * ⟪U unitAxis,U v⟫_ℝ| ≤
      ε * ‖U unitAxis‖^2 := by
  intro U
  have hu : Equivariant U := equivariant hc hb _ _ h
  have h₁ := le_add_of_nonneg_right (a := a) hδ
  have hh := estimate hc hb ht ha hε he (upper hc hb h₁ F v) (lower hc hb h₁ F v)
  rw [← real_inner_smul_right,← inner_sub_right]
  refine ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_left hh (norm_nonneg _))).trans_eq ?_
  change ‖U unitAxis‖ * (ε * ‖U v‖) = _
  rw [uniform hc hu hv]
  ring

theorem error (h : Equivariant F) (ht : Test s d r z e) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : ∀ i ∈ s, 1 - ((r i)^δ)^2 ≤ ε^2) :
    let U := piece hc hb a (a+δ) F
    |sample s d r z U - frozen s d r z (a+δ) U| ≤
      ((∑ i ∈ s, |d i|) * ε) * ‖U unitAxis‖^2 := by
  intro U
  rw [sample,frozen,← Finset.sum_sub_distrib,mul_assoc,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left
    (approx hc hb h (ht.radius hi) ha hδ hε (he i hi) (point_unit (ht.unit i hi)))
    (abs_nonneg _)

theorem cost (h : Family W F e) (ht : Test s d r z e) (ha : 0 ≤ a)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (he : ∀ i ∈ s, 1 - ((r i)^δ)^2 ≤ ε^2) :
    let U := piece hc hb a (a+δ) F
    0 ≤ sample s d r z U + ((∑ i ∈ s, |d i|) * ε) * ‖U unitAxis‖^2 := by
  have hh := freeze hc hb h ht (le_add_of_nonneg_right (a := a) hδ)
  have hv := (abs_le.mp (error hc hb h.frame ht ha hδ hε he)).1
  dsimp only
  linarith only [hh,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Energy
end
