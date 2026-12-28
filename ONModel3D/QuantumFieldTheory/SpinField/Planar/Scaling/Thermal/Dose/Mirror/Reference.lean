module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror.Direction

/-! The normalized bond is itself a moving packet. Its pairing with
any null probe at offset 10n vanishes exactly, and its squared norm
is the measured bond ratio squared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror

open Critical Scalar Filter MeasureTheory NonGaussian Stress.Fixed
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Observable}
  {k l : ℕ} {C U L α e δ : ℝ} {n r : ℕ → ℕ} {X : ℕ → Observable}

def bond (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : ℕ) : Observable :=
  (Unit.p ν l)⁻¹ • reference ν

def pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (l : ℕ) (F G : Observable) : ℝ :=
  ∫ σ, F σ * G (σ ∘ axisReflection 1 (2 * (10*l : ℕ))) ∂ν.toMeasure

private theorem reflected_bond (hν : IsFreeBoundaryState betaChi ν) (l : ℕ)
    (σ : SpinConfiguration 2) :
    reference ν (σ ∘ axisReflection 1 (2 * (10*l : ℕ))) = Unit.U ν (site l) σ := by
  have ht := (NonGaussian.Threshold.reflected hν).1.stationary
  have hd : (2:ℤ) * ↑(10*l : ℕ) = ↑(20*l : ℕ) := by omega
  rw [hd]
  simp only [Scalar.reference,Unit.U,ContinuousMap.sub_apply,ContinuousMap.const_apply,
    readings_bondValue ht]
  have he := congrFun (Unit.bond_mirror ↑(20*l : ℕ)) σ
  rw [QFTInfra.LatticeMaximalCorrelation.Normal.axis_mirror] at he
  exact congrArg (· - spinTwoPoint ν (Pi.single 0 1)) he

theorem pairing_null (hν : IsFreeBoundaryState betaChi ν) (h : meter ν l F = 0) :
    pairing ν l F (bond ν l) = 0 := by
  rw [meter,div_eq_zero_iff] at h
  have h0 := h.resolve_right (pow_ne_zero 2 (Unit.p_pos hν _).ne')
  simp only [pairing,bond,Pi.smul_apply,smul_eq_mul,reflected_bond hν,
    mul_left_comm (F _) (Unit.p ν l)⁻¹,integral_const_mul,h0,mul_zero]

theorem pairing_self (hν : IsFreeBoundaryState betaChi ν) (l : ℕ) :
    pairing ν l (bond ν l) (bond ν l) = (Unit.p ν (20*l) / Unit.p ν l)^2 := by
  have he : (∫ σ, reference ν σ * Unit.U ν (site l) σ ∂ν.toMeasure) =
      Unit.p ν (20*l)^2 := (Unit.heatCov_eq ν (20*l)).symm.trans (Unit.p_sq hν _).symm
  simp only [pairing,bond,Pi.smul_apply,smul_eq_mul,reflected_bond hν,
    mul_mul_mul_comm (Unit.p ν l)⁻¹ _ (Unit.p ν l)⁻¹,integral_const_mul,he]
  ring

theorem pairing_limit (hν : IsFreeBoundaryState betaChi ν) (hs : Unit.Scale ν n e) :
    Tendsto (fun i => pairing ν (n i) (bond ν (n i)) (bond ν (n i))) atTop
      (𝓝 (((20:ℝ)^(-e))^2)) := by
  refine ((hs 20 (by norm_num)).pow 2).congr fun i => ?_
  rw [pairing_self hν]
  rw [show (20:ℝ) * (n i:ℝ) = ↑(20 * n i : ℕ) by norm_num, Nat.floor_natCast]

theorem Packet.reference (h : Packet ν (e+α) n r X) (hν : IsFreeBoundaryState betaChi ν)
    (ha : 0 < α) (hb : Bound ν k C U L) (hs : Unit.Scale ν n e) :
    Packet ν (e+α) n r (fun i => bond ν (n i)) := by
  refine ⟨h.strict,h.start,h.positive,fun i => scale (reference_test ν (h.start i)) _,
    h.small,2*U,mul_pos zero_lt_two hb.unit,?_⟩
  intro v hv hv'
  have he : v^(-e) < 2 * v^(-(e+α)) := by
    have h₁ := Real.rpow_le_rpow_of_exponent_ge hv hv' (show -(e+α) ≤ -e by linarith)
    linarith only [h₁,Real.rpow_pos_of_pos hv (-(e+α))]
  have hn := (tendsto_nat_floor_mul_atTop _ hv).comp h.strict.tendsto_atTop
  filter_upwards [hn.eventually_ge_atTop k,(hs v hv).eventually_le_const he] with i hi hi'
  let j := ⌊v * (n i:ℝ)⌋₊
  have h₁ := (div_le_iff₀ (Unit.p_pos hν j)).mp (hb.anchor j hi)
  rw [bond,prediction_smul,abs_of_pos (inv_pos.mpr (Unit.p_pos hν _)),inv_mul_eq_div]
  refine (div_le_div_of_nonneg_right h₁ (Unit.p_nonneg ν _)).trans ?_
  rw [mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left hi' hb.unit.le).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Mirror
end
