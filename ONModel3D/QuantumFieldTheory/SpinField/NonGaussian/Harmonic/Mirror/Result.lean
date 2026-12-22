module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror.Cap

/-! Distant ordinary and dressed legs share one reciprocal-distance estimate on the actual free state. All choices of the auxiliary orientation are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror

open MeasureTheory Threshold Dipole Bridge
open NearLeg.Label NearLeg.Mirror
open Qualification (amplitude amplitude_pos)
open Dipole.Label (Far)
open QFTInfra.LatticeMaximalCorrelation (Normal)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {x y u v w : Site} {l r d : ℕ}
    {B C U δ : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram ProbabilityTheory
open XY (evaluation)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2)
open Critical (rotate)
open QFTInfra.LatticeMaximalCorrelation (Normal.axis)

variable {b e : Bool}

def Decay (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) (B K : ℝ) :=
  ∀ {x y u v b e}, Kind r b x u → Kind r e y v → Far l x y →
    corr ν (character x u / character y v) ≤
      K * r / dist x y * (unit B b * unit B e * axial ν r)

theorem predict (hν : IsFreeBoundaryState betaChi ν) (hr : 0 < r)
    (hl : 3 ≤ l) (hB : 0 < B) (h : Two ν (l*r) r B)
    {K : ℝ} (hK : 0 < K) (he : Harmonic.Prediction.Estimate (Spin 2) K) :
    Decay ν r (l*r) B (K*l) := by
  intro x y u v b e hx hy hg
  have hv := axial_pos hν r
  have hu := unit_pos hB b
  have hw := unit_pos hB e
  have hd : 2*r ≤ l*r := Nat.mul_le_mul_right _ (by omega)
  have hh := he.predict hK (family hν r b) (family hν r e) (by omega : 0 < l*r) hd
    (by positivity) (by positivity) (cap hν (by omega) h b) (cap hν (by omega) h e)
    (F := signal x u) (G := signal y v) (x := x) (y := y) ⟨u,hx,rfl⟩ ⟨v,hy,rfl⟩ hg
  have ht := (le_abs_self _).trans hh
  rw [pair hν,Nat.cast_mul,show unit B b ^ 2 * axial ν r / 2 *
    (unit B e ^ 2 * axial ν r / 2) = (unit B b * unit B e * axial ν r / 2)^2 by ring,
    Real.sqrt_sq (by positivity)] at ht
  exact ((div_le_iff₀ (by norm_num : (0:ℝ)<2)).mp ht).trans_eq (by ring)

theorem constants (hν : IsFreeBoundaryState betaChi ν) :
    ∃ (L : ℕ) (K C : ℝ), 3 ≤ L ∧ 0 < K ∧ 0 < C ∧ ∀ r : ℕ, 0 < r →
      Decay ν r (L*r) (C * amplitude ν (r/4)) K := by
  obtain ⟨L,C,hL,hC,ha⟩ := reflected_two hν
  obtain ⟨K,hK,hb⟩ := Harmonic.Prediction.estimate (Spin 2)
  have h₀ : 0 < L := by omega
  exact ⟨L,K*L,C,hL,by positivity,hC,fun r hr =>
    predict hν hr hL (mul_pos hC (amplitude_pos hν _)) (ha r hr) hK hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Mirror
end
