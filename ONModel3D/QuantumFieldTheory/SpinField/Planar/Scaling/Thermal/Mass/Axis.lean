module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Drop.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Positive
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! The inverse correlation length of the free XY model, as in
particle-vortex-duality/work/mass/threshold.md. Reflection positivity at
site and bond planes makes successive logarithmic drops decrease. Their
Cesàro mean is the negative logarithm of the full dot product per step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial Regular)
open NonGaussian (betaChi)
open scoped Topology

variable {β : ℝ}

/-- Logarithmic decrease of the axial dot product over one lattice step. -/
def logDrop (β : ℝ) (n : ℕ) : ℝ :=
  Real.log (axial (XY.freeState β) n) - Real.log (axial (XY.freeState β) (n + 1))

/-- The homogeneous, infinite-volume magnetic mass in lattice units.
The exponential rate formula is `tendsto_m`. -/
def m (β : ℝ) : ℝ := ⨅ n, logDrop β n

theorem free_regular (hβ : β ∈ Set.Ioc 0 betaChi) : Regular (XY.freeState β) := by
  have hz := zero_of_le_critical_of_two_le (by decide) hβ.1
    (hβ.2.trans NonGaussian.Threshold.betaChi_le_critical)
  obtain ⟨hr,hs,hp⟩ := Threshold.signed_input hβ.1 hz
    (XY.freeState_stationary hβ.1.le) (XY.freeState_gibbs β)
  exact ⟨hr,hs,hp.twoPoint_nonneg⟩

theorem free_axial_pos (hβ : 0 < β) (n : ℕ) : 0 < axial (XY.freeState β) n :=
  NonGaussian.Bridge.Arm.spinTwoPoint_pos hβ _

@[simp] theorem free_axial_zero (β : ℝ) : axial (XY.freeState β) 0 = 1 := by
  simp [axial]

theorem logDrop_nonneg (hβ : β ∈ Set.Ioc 0 betaChi) (n : ℕ) : 0 ≤ logDrop β n :=
  sub_nonneg.mpr (Real.log_le_log (free_axial_pos hβ.1 _)
    ((free_regular hβ).axial_antitone (Nat.le_succ n)))

theorem logDrop_antitone (hβ : β ∈ Set.Ioc 0 betaChi) : Antitone (logDrop β) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have hp := free_axial_pos hβ.1
  have hc := Real.log_le_log (sq_pos_of_pos (hp _)) ((free_regular hβ).axial_logConvex n 1)
  rw [Real.log_pow, Nat.cast_two, Real.log_mul (hp _).ne' (hp _).ne', mul_one] at hc
  unfold logDrop
  linarith only [hc]

private theorem logDrop_bddBelow (hβ : β ∈ Set.Ioc 0 betaChi) :
    BddBelow (Set.range (logDrop β)) :=
  ⟨0, Set.forall_mem_range.mpr (logDrop_nonneg hβ)⟩

theorem m_nonneg (hβ : β ∈ Set.Ioc 0 betaChi) : 0 ≤ m β :=
  le_ciInf (logDrop_nonneg hβ)

theorem m_le_logDrop (hβ : β ∈ Set.Ioc 0 betaChi) (n : ℕ) : m β ≤ logDrop β n :=
  ciInf_le (logDrop_bddBelow hβ) n

theorem tendsto_logDrop (hβ : β ∈ Set.Ioc 0 betaChi) :
    Tendsto (logDrop β) atTop (𝓝 (m β)) :=
  tendsto_atTop_ciInf (logDrop_antitone hβ) (logDrop_bddBelow hβ)

/-- The large-distance rate exists at each fixed inverse temperature,
including the susceptibility threshold. -/
theorem tendsto_m (hβ : β ∈ Set.Ioc 0 betaChi) :
    Tendsto (fun n : ℕ => -Real.log (axial (XY.freeState β) n) / (n : ℝ))
      atTop (𝓝 (m β)) := by
  refine (tendsto_logDrop hβ).cesaro.congr fun n => ?_
  unfold logDrop
  rw [Finset.sum_range_sub' (fun i => Real.log (axial (XY.freeState β) i)),
    free_axial_zero, Real.log_one, zero_sub, div_eq_inv_mul]

theorem m_antitoneOn_Ioc : AntitoneOn m (Set.Ioc 0 betaChi) := by
  intro β hβ γ hγ h
  refine le_of_tendsto_of_tendsto' (tendsto_m hγ) (tendsto_m hβ) fun n => ?_
  exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log (free_axial_pos hβ.1 n)
    (Threshold.free_twoPoint_mono hβ.1.le h _))) (Nat.cast_nonneg _)

theorem m_antitoneOn : AntitoneOn m (Set.Ioo 0 betaChi) :=
  m_antitoneOn_Ioc.mono Set.Ioo_subset_Ioc_self

/-- The exponential bound also holds with an arbitrary nonzero starting
distance. This keeps the near endpoint normalization in dose/whole.md (2). -/
theorem axial_add_le_exp (hβ : β ∈ Set.Ioc 0 betaChi) (r n : ℕ) :
    axial (XY.freeState β) (r + n) ≤
      Real.exp (-(n : ℝ) * m β) * axial (XY.freeState β) r := by
  have hp := free_axial_pos hβ.1
  rw [← Real.log_le_log_iff (hp _) (mul_pos (Real.exp_pos _) (hp _)),
    Real.log_mul (Real.exp_pos _).ne' (hp _).ne', Real.log_exp]
  induction n with
  | zero => simp
  | succ n ih =>
    have h := m_le_logDrop hβ (r + n)
    unfold logDrop at h
    rw [← Nat.add_assoc, Nat.cast_succ]
    linarith only [h, ih]

theorem axial_ratio_le_exp (hβ : β ∈ Set.Ioc 0 betaChi) (r : ℕ) :
    axial (XY.freeState β) (2 * r) / axial (XY.freeState β) r ≤
      Real.exp (-(r : ℝ) * m β) := by
  rw [two_mul, div_le_iff₀ (free_axial_pos hβ.1 r)]
  exact axial_add_le_exp hβ r r

theorem axial_le_exp (hβ : β ∈ Set.Ioc 0 betaChi) (n : ℕ) :
    axial (XY.freeState β) n ≤ Real.exp (-(n : ℝ) * m β) := by
  simpa only [zero_add, free_axial_zero, mul_one] using axial_add_le_exp hβ 0 n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
end
