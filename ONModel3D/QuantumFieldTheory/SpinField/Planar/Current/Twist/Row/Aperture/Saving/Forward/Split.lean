module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Sparse.Embedding
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Meeting.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Split.Annulus

/-! Use the same-sign splitting estimate only at the free critical
point. The comparison at each integer radius supplies the zero-mass
density input, and the flat sequence makes the normalized split
four-point function small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward

open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial axial_pos betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)
open NonGaussian.Long.Range (dyadicWeight_le_weight regular_iff_weight)
open Scaling.Record.Axis (volumeWeight)
open Scaling.Thermal (m m_betaChi)
open Scaling.Thermal.Length (relative relative_pos Density)
open Region.Sparse (critical)

local notation "ν" => XY.freeState betaChi

variable {j i k : ℕ} {p A C U ε M : ℝ} {u : ℕ → ℕ}

def SplitBound (j k : ℕ) (a D ε : ℝ) : Prop :=
  ∀ z, ∀ e ∈ Scaling.Thermal.Length.ends a D j z,
    ∀ x y : Site, dist x z ≤ 3 * (2:ℝ)^(j-k) → dist y z ≤ 3 * (2:ℝ)^(j-k) →
    fourPoint ν x y e.1 e.2 ≤ ε * axial ν (2^j)^2

private theorem critical_density (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R) :
    ∃ c > (0:ℝ), Density 0 c := by
  obtain ⟨c,hc,h⟩ := Axis.density_lower free_at_chi (by linarith only [hp]) hA hg 1
  refine ⟨c,hc,fun β hb r hr hm => ?_⟩
  have hβ : β = betaChi := hb.2.eq_or_lt.resolve_right fun ht =>
    hm.not_gt (mul_pos (Nat.cast_pos.mpr hr) (Scaling.Thermal.m_pos
      ⟨(Scaling.Thermal.Length.in_band hb).1,ht⟩))
  subst β
  change c * Threshold.boxDensity ν r ≤ axial ν r
  simpa only [one_mul] using h r hr

private theorem split_charge {f : ℝ} (hC : 0 < C) (hU : 0 < U)
    (hr : Charge.Regular (amplitude ν) (-(3/2)) C (2^j))
    (he : relative betaChi j ≤ ε / (U*C) * relative betaChi i)
    (hf : f * relative betaChi i ≤ U * axial ν (2^j) * NearLeg.width ν (3/2) j) :
    f ≤ ε * axial ν (2^j)^2 := by
  have hw : NearLeg.width ν (3/2) j ≤ C * amplitude ν (2^j) :=
    (dyadicWeight_le_weight ..).trans ((regular_iff_weight (by positivity)).mp hr)
  have hg := axial_pos free_at_chi (2^j)
  have ha : amplitude ν (2^j) ≤ ε / (U*C) * relative betaChi i * axial ν (2^j) :=
    (div_le_iff₀ hg).mp he
  apply le_of_mul_le_mul_right _ (relative_pos betaChi_pos i)
  refine (hf.trans (mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left ha hC.le))
    (mul_pos hU hg).le)).trans_eq ?_
  field_simp

theorem split_bound (hp : 3/2 < p) (hA : 0 < A)
    (hg : ∀ R, Charge.Regular (boxSum ν) p A R)
    (hw : ∃ D > (0:ℝ), ∀ i j : ℕ, i ≤ j → volumeWeight ν i ≤ D * volumeWeight ν j)
    (hM : 0 < M) (hf : Contact.Flat ν u M) (hu : Tendsto u atTop atTop)
    {a : ℝ} (ha : 0 < a) (D : ℝ) (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n in atTop, SplitBound (u n) k a D ε := by
  obtain ⟨c,hc,hd⟩ := critical_density hp hA hg
  obtain ⟨C,hC,hr⟩ := records hw
  obtain ⟨J,U,hU,h⟩ := Meeting.point (ρ := 3/2) (by norm_num) (by norm_num) hc hd hC ha D 1
  have hC' := zero_lt_one.trans_le hC
  filter_upwards [eventually_ge_atTop J,ratio hp hA hg hM hf hu (div_pos he (mul_pos hU hC'))]
    with k hk hk'
  filter_upwards [hu.eventually (eventually_ge_atTop k),hk'] with n hn hn' z e h₁ x y hx hy
  rw [fourPoint_swap]
  refine split_charge hC' hU (hr (u n)) hn' ?_
  have ht : (2:ℝ)^(u n) * m betaChi ≤ 0 := by rw [m_betaChi,mul_zero]
  refine h critical (u n-k) (u n) (by omega) ht (hr (u n-k)) z e h₁ x ?_ y ?_
  · rw [Scaling.Thermal.Length.Split.mem,← dist_eq_norm]
    simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat] using hx
  rw [Scaling.Thermal.Length.Split.mem,← dist_eq_norm]
  simpa only [one_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_two,Nat.cast_ofNat] using hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Forward
end
