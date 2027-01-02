module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Actual.Surface
import Mathlib.Tactic.Positivity

/-! Keep the physical depth cofinal among refinements, and choose the
time and spatial neighborhoods independently of that depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual


open Network Network.Flow Filter
open scoped Topology

theorem time_small (α θ : Wide) (B : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ z : ℝ in 𝓝 0,
      |z| * (4*Acceleration.Start.factor B (θ.val-α.val)) ≤ min ρ (ρ^2) := by
  have ht := (continuous_abs.tendsto (0:ℝ)).mul_const
    (4*Acceleration.Start.factor B (θ.val-α.val))
  rw [abs_zero,zero_mul] at ht
  exact ht.eventually_le_const (lt_min hρ (by positivity))

theorem survey_budget (W : ℝ) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R ∧ W*(5*R) ≤ 1/2 := by
  have ht : Tendsto (fun R : ℝ => R) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_right nhdsWithin_le_nhds
  have hu := (ht.const_mul 5).const_mul W
  rw [mul_zero,mul_zero] at hu
  exact (Eventually.and (show ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R from self_mem_nhdsWithin)
    (hu.eventually_le_const (by norm_num)))

theorem refined (χ : Atlas.Resolution) {p : ℕ → Prop}
    (h : ∀ᶠ n in atTop, χ.N ∣ n → p n) :
    ∀ᶠ N in atTop, 0 < N ∧ p (χ.width N) := by
  have ht : Tendsto χ.width atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left _ χ.hN)
      (tendsto_pow_atTop_atTop_of_one_lt χ.hb)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually h] with N hN h
  exact ⟨hN,h (dvd_mul_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual
end
