module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair.Wick

/-! Subtract the vacuum before applying the heat operator. Both cross
matchings stay bounded all the way to zero radius, so the centered
state has norm of order t to the power 2Δ. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Stress.Geometry
open NonGaussian NonGaussian.Pairing
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (emptyWord vacuum raw_inner vacuum_weight)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ p t : ℝ} {x y : Magnetic K Δ}
    {n : ℕ} {z : Config 2 n} {i : Fin 3}

def remove (x : Magnetic K Δ) := x - ⟪x,vacuum K Δ⟫_ℝ • vacuum K Δ

theorem remove_mem (hv : UnitVacuum K Δ) (hx : x ∈ space K Δ) :
    remove x ∈ centered K Δ := by
  refine ⟨(space K Δ).sub_mem hx ((space K Δ).smul_mem _ (vacuum_mem K Δ)),?_⟩
  rw [remove,inner_sub_left,real_inner_smul_left,show ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1 from hv,
    mul_one,sub_self]

theorem removed (hx : x ∈ centered K Δ) : remove x = x := by
  rw [remove,(mem_iff.mp hx).2,zero_smul,sub_zero]

theorem flow_norm (h : Dose.Leg.Geometry K Δ) (hv : UnitVacuum K Δ)
    (ht : UnitRadius t) (x : Magnetic K Δ) :
    ‖flow (magneticExtension K) Δ t (remove x)‖^2 =
      ⟪x,flow (magneticExtension K) Δ (t*t) x⟫_ℝ -
      ⟪x,vacuum K Δ⟫_ℝ * ⟪vacuum K Δ,flow (magneticExtension K) Δ (t*t) x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq,flow_inner h.conformal h.bounded ht ht,
    remove,map_sub,map_smul,Dose.Neutral.Dipole.flow_vacuum h (ht.mul ht),
    inner_sub_left,inner_sub_right,real_inner_smul_left,inner_sub_right,
    real_inner_smul_right,real_inner_smul_right,show ⟪vacuum K Δ,vacuum K Δ⟫_ℝ = 1 from hv]
  ring

theorem edge_continuous (Δ : ℝ) (i j : Fin 2) {u v : Point 2}
    (hu : 1 < radius u) (hv : radius v < 1) :
    ContinuousOn (fun t : ℝ => edge Δ i j u (t • v)) (Set.Icc 0 1) := by
  by_cases he : i = j
  · intro r hr
    have hn : u ≠ r • v := by
      intro h
      rw [h,radius_smul hr.1] at hu
      exact hu.not_ge ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hr.2).trans hv.le)
    have ht := continuous_radius.comp
      (continuous_const.sub (continuous_id.smul continuous_const) :
        Continuous fun s : ℝ => u - s • v)
    simp only [edge,he,ite_true,Collision.powerKernel]
    exact (ht.continuousAt.rpow_const (Or.inl (radius_pos (sub_ne_zero.mpr hn)).ne')).continuousWithinAt
  simp only [edge,he,ite_false]
  exact continuousOn_const

theorem bridge_bound (Δ : ℝ) (l : Fin 2 → Fin 2) {w : Config 2 2} (hw : Good w) :
    ∃ B ≥ (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, bridge Δ l l w (s • w) ≤ B := by
  have he (i j : Fin 2) := edge_continuous Δ (l i) (l j) ((hw.word l).outside i) (hw.2.2 j)
  have hc : ContinuousOn (fun s => bridge Δ l l w (s • w)) (Set.Icc (0:ℝ) 1) :=
    continuousOn_const.mul (((he 0 0).mul (he 1 1)).add ((he 0 1).mul (he 1 0)))
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun s hs => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm.trans_le ((hC s hs).trans (le_abs_self _)))⟩

theorem decay (h : Dose.Leg.Geometry K Δ) (hv : UnitVacuum K Δ) (hs : Sphere.Separated K Δ)
    (l : Fin 2 → Fin 2) {w : Config 2 2} (hw : Good w) :
    ∃ C ≥ (0:ℝ), ∀ t, UnitRadius t →
      ‖flow (magneticExtension K) Δ t (remove (state (magneticExtension K) Δ l w))‖ ≤
        t^(2*Δ) * C := by
  obtain ⟨B,hB,hb⟩ := bridge_bound Δ l hw
  refine ⟨Real.sqrt B,Real.sqrt_nonneg _,fun t ht =>
    le_of_sq_le_sq ?_ (mul_nonneg (Real.rpow_nonneg ht.1.le _) (Real.sqrt_nonneg _))⟩
  have hu := ht.mul ht
  rw [flow_norm h hv ht,flow_state h.conformal h.bounded hu l hw,energy_eq _ _ hu.1,
    Nat.cast_ofNat,real_inner_smul_right,real_inner_smul_right,mul_pow,Real.sq_sqrt hB,
    sq (t^_),← Real.mul_rpow ht.1.le ht.1.le,mul_left_comm,← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hu.1.le _)
  exact (sub_le_iff_le_add'.mpr (wick h l l hs hw (hw.shrink hu.1 hu.2))).trans
    (hb _ ⟨hu.1.le,hu.2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Pair
end
