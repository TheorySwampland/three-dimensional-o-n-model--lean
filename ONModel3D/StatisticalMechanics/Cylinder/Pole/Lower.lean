module

public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Phase
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Axis
public import ONModel3D.StatisticalMechanics.Cylinder.Pole.Slope
public import ONModel3D.StatisticalMechanics.Susceptibility.Orthogonal.Coordinate

/-! Lower semicontinuity of the stiffness when the field is removed.
The trial coefficient is the magnetization divided by the transverse amplitude.
Choose the nonzero testing frequency before taking the field to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole

open Filter MeasureTheory Stiffness Stiffness.Continuity
open Stiffness.Deficit (fieldPhase)
open Stiffness.Slab (fieldKernel fieldStiffness)
open ExternalField (unit zeroState)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {i j : Fin N} {β h ρ A : ℝ}

private theorem trial_algebra {q Q H D h : ℝ} (hh : 0 < h) (hD : 0 < D) (c : ℝ)
    (ht : (2 * (c * D / h) - 1) * q - (c * D / h) ^ 2 * Q ≤ D / 2 * H) :
    (2 * c - h / D) * (h * q) - c ^ 2 * (D * Q) ≤ h ^ 2 / 2 * H := by
  have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ h ^ 2 / D)
  convert he using 1 <;> field_simp

/-- The moment inequality in the Ward normalization of the selected state. -/
theorem fieldStiffness_trial (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β) (hh : 0 < h)
    {s : ℝ} (hs : 0 < s) (hπ : s < Real.pi) (c : ℝ) :
    (2 * c - h / (2 * (1 - Real.cos s))) * magnetization (fieldPhase β i h) i -
      c ^ 2 * (2 * (1 - Real.cos s) * (transform (fieldKernel β i j h) ![0,s,0]).re) ≤
      fieldStiffness β i j h := by
  have hK := Susceptibility.Kernel.summable hN hij hβ hh
  obtain ⟨hm,he⟩ := Susceptibility.Orthogonal.axis hN hij hβ hh 1
  rw [fieldPhase,Susceptibility.Kernel.ward hN hij hβ hh,fieldStiffness,← he]
  refine trial_algebra hh (mul_pos two_pos (gap_pos hs hπ)) c ?_
  rw [mul_div_cancel_left₀ _ two_ne_zero,← transform_zero hK]
  exact moment_lower (Susceptibility.Kernel.reflected hN hβ hh i) (transverse_kernel hN hij hβ hh)
    hK (Susceptibility.Kernel.nonneg hN hij hβ hh) hm hs hπ _

private theorem spin_density {ν : ProbabilityMeasure (SpinConfiguration N)} {a : SpinSpace N}
    {F : Momentum → ℂ} (hr : IsReflectionPositiveState ν.toMeasure)
    (hF : HasSymbol (spinKernel ν a a) 0 F) :
    Density (spinKernel ν a a) (fun t => (F (toZone t)).re) := by
  rw [← component_autocov hr] at hF ⊢
  exact autocov_density hr (component_local ν a) hF

theorem field_axis_upper (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (law : ResponseLaw N β ρ A)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ s < Real.pi ∧ ∀ᶠ h in 𝓝[>] 0,
      2 * (1 - Real.cos s) * (transform (fieldKernel β i j h) ![0,s,0]).re < A + ε := by
  obtain ⟨_,F,hF,hA⟩ := zero_coefficients hij hβ hm law
  have hr := zero_reflected hβ i
  have hp : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have hr' : ∀ᶠ h in 𝓝[>] (0 : ℝ), IsReflectionPositiveState (fieldPhase β i h).toMeasure :=
    hp.mono fun _ hh => Susceptibility.Kernel.reflected hN hβ hh i
  have hF' := hp.mono fun _ hh => transverse_symbol hN hij hβ hh
  refine axis_upper hr' hF' ?_ hF hA hε
  exact ⟨(hr'.and hF').mono fun _ h => spin_density h.1 h.2,
    (hr'.and hF').mono fun _ h _ hk hk' => spin_nonneg h.1 h.2 hk hk',
    spin_density hr hF,fun _ hk hk' => spin_nonneg hr hF hk hk',
    tendsto_spinKernel (field_phase_limit hN hβ i) (hr'.mono fun _ r => r.stationary)
      hr.stationary (unit j).val⟩

theorem fieldStiffness_lower (hN : 2 ≤ N.val) (hij : i ≠ j) (hβ : 0 < β)
    (hm : 0 < spontaneousMagnetization N β) (law : ResponseLaw N β ρ A)
    {r : ℝ} (hr : r < ρ) :
    ∀ᶠ h in 𝓝[>] 0, r < fieldStiffness β i j h := by
  obtain ⟨hA,hprod⟩ := law.product hm
  let m := spontaneousMagnetization N β
  let c := m / A
  have hc : 0 < c := div_pos hm hA
  have he : c * A = m := div_mul_cancel₀ _ hA.ne'
  have hρ : c * m = ρ := by
    rw [show c = m / A from rfl,div_mul_eq_mul_div,← sq,div_eq_iff hA.ne']
    exact hprod.symm
  let ε := (ρ - r) / 2 / c ^ 2
  have hε : 0 < ε := by unfold ε; exact div_pos (half_pos (sub_pos.mpr hr)) (pow_pos hc 2)
  obtain ⟨s,hs,hπ,hq⟩ := field_axis_upper hN hij hβ hm law hε
  let D := 2 * (1 - Real.cos s)
  have htop : r < (2*c - 0 / D) * m - c ^ 2 * (A + ε) := by
    have hx : ε * c ^ 2 = (ρ - r) / 2 := div_mul_cancel₀ _ (pow_pos hc 2).ne'
    rw [zero_div,sub_zero]
    linarith only [hr,hρ,congrArg (c * ·) he,hx]
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hl := (((ht.div_const D).const_sub (2*c)).mul
    (magnetization_limit hN hβ i)).sub_const (c ^ 2 * (A + ε))
  filter_upwards [self_mem_nhdsWithin,hq,hl.eventually_const_lt htop] with h hh hq' ha
  refine ha.trans_le (le_trans ?_ (fieldStiffness_trial hN hij hβ hh hs hπ c))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hq'.le (sq_nonneg c)) _

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Pole
end
