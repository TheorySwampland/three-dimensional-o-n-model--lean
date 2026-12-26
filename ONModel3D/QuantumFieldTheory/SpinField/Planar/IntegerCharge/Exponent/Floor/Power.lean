module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Dyadic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Axis
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Magnetic.Density
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Qualification.Witness
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Failure of the charge floor would give a square-summable power
bound for the inner dyadic envelope. The magnetic axial lower bound
also makes this power negligible on a long bridge. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor

open NonGaussian Scaling Scaling.Collision Filter
open NonGaussian.Long.Range (dyadicWeight_le_weight regular_iff_weight)
open NonGaussian.Qualification (amplitude amplitude_pos uniform_bound)
open NonGaussian.Threshold (axial axial_pos)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ p : ℝ}

theorem power (h : Magnetic ν S z μ Δ) (hn : ¬ ChargeFloor ν) :
    ∃ p C : ℝ, 3/2 < p ∧ 0 < C ∧ ∀ i : ℕ,
      NearLeg.width ν (11/4) i ≤ C * ((2:ℝ)^i)^(-p) := by
  obtain ⟨ε,he⟩ := not_forall.mp hn
  obtain ⟨hε,hv⟩ := not_imp.mp he
  let p := 3/2 + ε
  obtain ⟨B,hB,hb⟩ := h.wide
  have hpos := zero_lt_one.trans_le hB
  have ht : ∀ᶠ i : ℕ in atTop, NearLeg.width ν (11/4) i ≤ B * ((2:ℝ)^i)^(-p) := by
    filter_upwards [not_frequently.mp hv] with i hi
    refine ((dyadicWeight_le_weight (amplitude ν) (11/4) i).trans
      ((regular_iff_weight (by positivity)).mp (hb i))).trans ?_
    apply mul_le_mul_of_nonneg_left _ hpos.le
    apply (Real.logb_le_logb one_lt_two (amplitude_pos h.free _) (by positivity)).mp
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by positivity), Budget.logb_two_pow]
    exact (lt_of_not_ge hi).le
  obtain ⟨C,hC,hc⟩ := uniform_bound (T := fun _ => True)
    (a := fun i => ((2:ℝ)^i)^(-p)) (b := NearLeg.width ν (11/4))
    (fun _ => by positivity) hpos (ht.mono fun _ hi _ => hi)
  exact ⟨p,C,lt_add_of_pos_right _ hε,hC,fun i => hc i trivial⟩

theorem vanish (hp : 3/2 < p) {C : ℝ} (hC : 0 < C) (h : Magnetic ν S z μ Δ) :
    Tendsto (fun i : ℕ => C * ((2:ℝ)^i)^(-p) / axial ν (2^i)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hd,_⟩ := axis h
  have ht : Tendsto (fun i : ℕ => C * D * ((2:ℝ)^i)^(-(p - 3/2))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hp)).comp
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_mul (C * D)
  refine squeeze_zero (fun i => div_nonneg (by positivity) (axial_pos h.free _).le)
    (fun i => ?_) ht
  rw [div_le_iff₀ (axial_pos h.free _)]
  calc
    _ = C * ((2:ℝ)^i)^(-(p - 3/2)) * ((2:ℝ)^i)^(-(3/2:ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity), show -(p - 3/2) + -(3/2) = -p by ring]
    _ ≤ C * ((2:ℝ)^i)^(-(p - 3/2)) * (D * axial ν (2^i)) :=
      mul_le_mul_of_nonneg_left (hd i) (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor
