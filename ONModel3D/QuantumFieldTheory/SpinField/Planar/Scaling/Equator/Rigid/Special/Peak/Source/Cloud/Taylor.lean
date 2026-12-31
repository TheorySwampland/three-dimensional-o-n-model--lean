module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Compact
public import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reconstruct the exponential at fixed holes. The same
summable series will dominate the lattice coefficients for all
sufficiently fine meshes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ R M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

def ceiling (B L β R : ℝ) (n : ℕ) :=
  B * L^n * ways n * (mass R ^ n + rate β R ^ n) / n.factorial

theorem ceiling_summable (B L β R : ℝ) : Summable (ceiling B L β R) := by
  refine (Summable.mul_left B ((ways_series (L * mass R)).add
    (ways_series (L * rate β R)))).congr fun n => ?_
  simp only [ceiling, mul_pow]
  ring

theorem Bound.coeff {B L β : ℝ} {a b : Point 2} {F : Config 2 n → ℝ}
    (h : Bound β R (B * L^n) a b F) (hb : β ∈ Ioo (1/2 : ℝ) (3/4))
    (hp : 0 < B * L^n) (hm : AEStronglyMeasurable F (volumeBox R n)) :
    ‖(∫ x, F x ∂volumeBox R n) / n.factorial‖ ≤ ceiling B L β R n := by
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (abs_integral_le_integral_abs.trans
    (h.absolute (by linarith only [hb.1]) hb.2 hp hm)) (Nat.cast_nonneg _)

def coefficient (z : Config 2 m) (f : Point 2 → ℝ) (n : ℕ) :=
  (∫ x : Config 2 n, packet A v z f x) / n.factorial

def value (z : Config 2 m) (f : Point 2 → ℝ) := ∑' n, coefficient A v z f n

variable (h : Holes δ R M z f)
include h

theorem packet_second (n : ℕ) :
    Second (volumeBox R n) (expense A v δ M n ^ 2 * ((n : ℝ)^n * rate A.β R ^ n))
      (packet A v z f) :=
  (packet_bound A v h n).integral (by linarith only [A.exponent.1]) A.exponent.2
    (expense_pos A v h n).le (packet_measurable A v h n)

theorem packet_integrable (n : ℕ) : Integrable (packet (n := n) A v z f) := by
  refine (integrableOn_iff_integrable_of_support_subset (packet_supported A v h n)).mp ?_
  rw [IntegrableOn, volume_restrict]
  exact (packet_second A v h n).2.1

theorem coefficient_eq (n : ℕ) :
    coefficient A v z f n = (∫ x, packet A v z f x ∂volumeBox R n) / n.factorial := by
  rw [coefficient, ← volume_restrict, setIntegral_eq_integral_of_forall_compl_eq_zero]
  exact fun x hx => Classical.byContradiction fun he => hx (packet_supported A v h n he)

theorem coefficient_bound (n : ℕ) :
    ‖coefficient A v z f n‖ ≤ ceiling (basePrice A δ v) (unitPrice A δ * M) A.β R n := by
  rw [coefficient_eq A v h]
  exact Bound.coeff (packet_bound A v h n) A.exponent (expense_pos A v h n)
    (packet_measurable A v h n)

theorem value_summable : Summable (coefficient A v z f) :=
  (ceiling_summable _ _ _ _).of_norm_bounded (coefficient_bound A v h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
