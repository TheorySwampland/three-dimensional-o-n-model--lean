module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Mode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A directional cone bound on a low-energy band gives a vector bound on a
strictly smaller band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Filter MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation

variable {K : Type*} [TopologicalSpace K] {R : ℝ}

def Vector (D : Cone.Modes K 3 R) (η : ℝ) : Prop :=
  ∀ u : K, Real.sqrt ((D.px u) ^ 2 + (D.py u) ^ 2) ≤ (1 + η) * D.energy u

theorem shrink {γ : ℝ} (hR : 1 ≤ R) (hγ : 0 < γ) :
    ∃ S : ℝ, 1 ≤ S ∧ S ^ (-(1 / 4 : ℝ)) < R ^ (-(1 / 4 : ℝ)) ∧
      4 * S ^ (-(1 / 4 : ℝ)) ≤ γ := by
  have hlim := tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 4 : ℝ))
  have h₁ := hlim.eventually_lt_const (Real.rpow_pos_of_pos (zero_lt_one.trans_le hR) (-(1 / 4 : ℝ)))
  have h₂ := hlim.eventually_le_const (div_pos hγ (by norm_num : (0 : ℝ) < 4))
  obtain ⟨S, hS, hsmall, hγS⟩ := ((eventually_ge_atTop (1 : ℝ)).and (h₁.and h₂)).exists
  exact ⟨S, hS, hsmall, by linarith only [hγS]⟩

variable {ν : Grid.Law} {t j k : Fin 3} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    {L : Spectrum.Layer ν t H}

theorem subband (J : Spectrum.Joint L K) {S γ η : ℝ}
    (hR : 1 ≤ R) (hS : 1 ≤ S) (hj : J.Axial j) (hk : J.Axial k)
    (ht : S ^ (-(1 / 4 : ℝ)) < R ^ (-(1 / 4 : ℝ))) (hγ : 4 * S ^ (-(1 / 4 : ℝ)) ≤ γ)
    (h : ∀ u : J.band R, Real.exp (-(R ^ (-(1 / 4 : ℝ)))) < J.level u →
      |J.momentum hR hk u| ≤ γ →
      Real.sqrt ((J.momentum hR hj u) ^ 2 + (J.momentum hR hk u) ^ 2) ≤ (1 + η) * J.energy R u) :
    Vector (J.modes hS hj hk) η := by
  intro u
  have hinside : Real.exp (-(R ^ (-(1 / 4 : ℝ)))) < J.level u :=
    (Real.exp_lt_exp.mpr (neg_lt_neg ht)).trans_le u.property
  let z : J.band R := ⟨u.val, hinside.le⟩
  have hspeed : 1 + 3 * S ^ (-(1 / 2 : ℝ)) ≤ 4 := by
    linarith only [Real.rpow_le_one_of_one_le_of_nonpos hS (show -(1 / 2 : ℝ) ≤ 0 by norm_num)]
  have hp : |J.momentum hS hk u| ≤ γ := calc
    _ ≤ (1 + 3 * S ^ (-(1 / 2 : ℝ))) * J.energy S u := (J.low hS hk u).2.2
    _ ≤ 4 * J.energy S u := mul_le_mul_of_nonneg_right hspeed (J.energy_nonneg u)
    _ ≤ _ := (mul_le_mul_of_nonneg_left (J.energy_le u) zero_le_four).trans hγ
  exact h z hinside hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
