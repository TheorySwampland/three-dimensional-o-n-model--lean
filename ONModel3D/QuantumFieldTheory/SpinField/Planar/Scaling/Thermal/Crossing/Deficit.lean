module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Relative.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Deficit

/-! The calibration of the magnetic probe compares the sharp-box
density to the axial covariance. A uniform twist estimate then
forces strict negativity at every critical cluster, including
clusters not obtained as full mesh limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter NonGaussian
open NonGaussian.Threshold (axial boxDensity betaChi_pos free_at_chi)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2}

theorem Recovers.axial_density (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) :
    ∃ c > (0 : ℝ), ∀ᶠ n in atTop, c * boxDensity ν n ≤ axial ν n := by
  obtain ⟨C,hC,hb⟩ := h.b_comparable hν hf
  obtain ⟨_,U,_,hU,hu⟩ := Equator.Rigid.calibration hν hS hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu (fun n => n+1) Nat.succ_pos
    (tendsto_add_atTop_nat 1))
  refine ⟨(U*C)⁻¹,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ m =>
    have hm := (hN m (by omega)).2
    have hp := (probeUnit ν S f (reciprocal (m+1) (Nat.succ_pos m))).property
    have hd : boxDensity ν (m+1) ≤ U * b ν S f (m+1)^2 := by
      rw [b,dite_eq_left (Nat.succ_pos m),inv_pow,← div_eq_mul_inv,
        le_div_iff₀' (sq_pos_of_pos hp)]
      exact hm
    rw [inv_mul_le_iff₀ (mul_pos hU hC),mul_assoc]
    exact hd.trans (mul_le_mul_of_nonneg_left (hb _).2 hU.le)

theorem Recovers.critical_gap (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) :
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop, ε ≤ Charge.gap ν n := by
  obtain ⟨c,hc,ha⟩ := h.axial_density hν hf
  obtain ⟨ε,hε,hg⟩ := Length.gap_of_axial ht hc
  rw [StatisticalMechanics.free_unique hν free_at_chi] at ha ⊢
  let b : Length.Band := ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩
  refine ⟨ε,hε,?_⟩
  filter_upwards [eventually_ge_atTop 64,ha] with n hn hax
  exact hg b n hn hax

theorem Recovers.negative (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ht : Current.BoundedTwist) (hQ : Q ∈ clusterLaws ν S f) :
    ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ g : Fin 4 → RealTest, IsQuartet g →
      fourthCumulant Q e g < 0 := by
  obtain ⟨a,ha,hl⟩ := hQ
  obtain ⟨ε,hε,hg⟩ := h.critical_gap hν hf ht
  exact (Equator.strict_of_mesh_gap hν hS hf ha hl hε ((meshRadius_tendsto ha).eventually hg)).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
