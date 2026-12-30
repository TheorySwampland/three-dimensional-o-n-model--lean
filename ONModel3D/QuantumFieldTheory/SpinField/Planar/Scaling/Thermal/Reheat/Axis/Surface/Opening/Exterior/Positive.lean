module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Positive
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Positive
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximation by cylinders above a positive time. The height
and box of the lattice support are independent of the changing
normalization of the sampled field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Positive

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery (location)
open QFTInfra.Foundation
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open Recovery.Strong.Magnetic (info)
open Recovery.Strong.Exterior (Cylinder)
open scoped RealInnerProductSpace

variable {S : LatticeFamily} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem approximate (hS : IsRawField S) (hμ : μ ∈ Reheat.family S)
    (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Y : Field 2 → ℝ) (hY : Cylinder Set.univ Y) (K : Set (Point 2)),
      IsCompact K ∧ K ⊆ {z | 0 < z 0} ∧ Measurable[info K] Y ∧
      ‖x - (hY.memLp μ.toMeasure).toLp Y‖ ≤ ε := by
  obtain ⟨f,hf,hfx⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp
    ((Plane.Arm.supported hS hμ hx).1)
  obtain ⟨Y,hY,hy⟩ := Recovery.Strong.Exterior.dense μ hf.measurable
    ((Lp.memLp x).ae_eq hfx) (pow_pos hε 2)
  obtain ⟨hY',K,hK,hplus,hYK⟩ := Planar.Recovery.Plane.Footprint.Exterior.Positive.compact_global hY
  let g := (hY'.memLp μ.toMeasure).toLp Y
  have he : ‖x-g‖^2 = ∫ ω, (f ω-Y ω)^2 ∂μ.toMeasure := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub x g,hfx,(hY'.memLp μ.toMeasure).coeFn_toLp]
      with ω hsub hxf hg
    change g ω = Y ω at hg
    simp only [hsub,Pi.sub_apply,hxf,hg,Real.inner_apply,sq]
  exact ⟨Y,hY',K,hK,hplus,hYK,(sq_le_sq₀ (norm_nonneg _) hε.le).mp (he.trans_le hy.le)⟩

theorem lattice_support (hS : IsRawField S) (z : ℕ → Spacing) (ha : Vanishing a)
    {K : Set (Point 2)} (hK : IsCompact K) (hplus : K ⊆ {z | 0 < z 0})
    {Y : Field 2 → ℝ} (hY : Measurable[info K] Y) :
    ∃ s > (0:ℝ), ∃ N : ℕ, 1 ≤ N ∧ ∀ᶠ n in atTop,
      ∃ P : Finset Site, P ⊆ box (N * Recovery.Plane.Hole.Reduce.radius a n) ∧
        (∀ y ∈ P, s ≤ (a n).val * (y 0 : ℝ)) ∧
        DependsOn (Y ∘ Recovery.Strong.Mesh.field S (fun _ => z n) (a n)) (P : Set Site) := by
  have hheight : ∃ s > (0:ℝ), ∀ x ∈ K, s ≤ x 0 := by
    by_cases hne : K.Nonempty
    · obtain ⟨x,hx,hm⟩ := hK.exists_isMinOn hne (continuous_apply (0 : Fin 3)).continuousOn
      exact ⟨x 0,hplus hx,fun _ hy => hm hy⟩
    · exact ⟨1,one_pos,fun x hx => (hne ⟨x,hx⟩).elim⟩
  obtain ⟨s,hs,hheight⟩ := hheight
  obtain ⟨C,hC⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_ge C
  refine ⟨s,hs,2*(N+1),by omega,?_⟩
  filter_upwards [(Recovery.Plane.Hole.Reduce.radius_tendsto ha).eventually_ge_atTop 1] with n hn
  let hP := Current.Lattice.Identify.location_finite hK (a n)
  refine ⟨hP.toFinset,?_,fun y hy => hheight _ (hP.mem_toFinset.mp hy),?_⟩
  · have hn' : (1:ℝ) ≤ Recovery.Plane.Hole.Reduce.radius a n := by exact_mod_cast hn
    have hR : (a n).val⁻¹ ≤ 2*(Recovery.Plane.Hole.Reduce.radius a n : ℝ) := by
      have h : (a n).val⁻¹ < (Recovery.Plane.Hole.Reduce.radius a n : ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [h,hn']
    intro y hy
    refine Critical.mem_box_norm.mpr ((pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun j => ?_)
    rw [Int.norm_eq_abs]
    have H := (norm_le_pi_norm (location (a n) y) j).trans (hC _ (hP.mem_toFinset.mp hy))
    change ‖(a n).val * (y j : ℝ)‖ ≤ C at H
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (a n).property] at H
    calc
      _ ≤ ((N:ℝ)+1)*(a n).val⁻¹ := by
        rw [← div_eq_mul_inv]
        refine (le_div_iff₀ (a n).property).mpr ?_
        rw [mul_comm]
        linarith only [H,hN]
      _ ≤ ((N:ℝ)+1)*(2*(Recovery.Plane.Hole.Reduce.radius a n : ℝ)) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by push_cast; ring
  · rw [hP.coe_toFinset]
    exact Recovery.Strong.Magnetic.local_lattice hS (fun _ => z n) (a n) hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Positive
end
