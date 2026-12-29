module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Start
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode.Limit

/-! The leading coefficient of one cluster determines a positive
starting value on its realizing sequence. The same sequence
supplies the upper bound on the weighted walls. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin

open Filter

variable {P Y : FieldLaw 2} {G d : ℝ → ℝ} {m : ℝ → ℝ → ℝ} {H A : Dipole}
  {α Δ γ e a D W : ℝ} {S : ℕ → ℝ}

theorem start (hG : ∀ t, 0 < t → 0 < G t) (hγ : 0 < γ)
    (hbound : ∃ B > (0:ℝ), ∀ j : ℕ, ((2:ℝ)^j)^e * level m S j ≤ B)
    (hw : WallBound m W)
    (hl : Limit P G d S Y Δ e) (hα : 0 < α) (ha : 0 < a)
    (hr : Radial Y H A Δ e α a 1 D) :
    Start γ d m (covariance P G H A) S := by
  obtain ⟨B, hB, hu⟩ := hbound
  obtain ⟨c, hc, hca⟩ := exists_between ha
  refine ⟨4 * B, by positivity, c, hc, ?_⟩
  filter_upwards [(Mode.leading hr hα).eventually_const_lt hca] with k hk
  exact (hl.eventually_history hγ.le hw hB hu k).and
    (((hl.weighted hG H A k).eventually_const_lt hk).mono fun _ hi => hi.le)

/-- The initial index may depend on this cluster and its two
dipoles. Each admissible inner radius then works for every step. -/
theorem lower (hG : ∀ t, 0 < t → 0 < G t) (hγ : 0 < γ)
    (hd : ∀ s, 1 ≤ s → d s ≤ 11/4) (hc : Comparison γ d m (covariance P G H A))
    (hm : Moving γ d m (covariance P G H A))
    (hbound : ∃ B > (0:ℝ), ∀ j : ℕ, ((2:ℝ)^j)^e * level m S j ≤ B)
    (hw : WallBound m W) (hl : Limit P G d S Y Δ e) (hα : 0 < α)
    (ha : 0 < a) (hr : Radial Y H A Δ e α a 1 D) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ᶠ i in atTop, ∃ c > (0 : ℝ), ∀ j : ℕ,
      c * ((2 : ℝ)^j * (2^k * S i))^(-(45:ℝ)/16) ≤
        covariance P G H A (S i) (2^j * (2^k * S i)) :=
  lower_of_start hl.large hγ hd hc hm (start hG hγ hbound hw hl hα ha hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Origin
