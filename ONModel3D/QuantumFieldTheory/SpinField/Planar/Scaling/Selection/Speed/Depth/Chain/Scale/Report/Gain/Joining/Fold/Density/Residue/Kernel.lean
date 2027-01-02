module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Jensen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass a moment bound for a signed combination of outputs through one conditional reporting law. Only the true record probabilities enter Jensen's inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue

open Finset Filter Real WordJet PowerSeries
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {Ω I : Type} [Fintype Ω]
    {q : Law Ω} {s : Finset I} {p : I → ℝ}
    {Y a : I → Ω → ℝ} {v : I → Direction} {B Z D η : ℝ} {i k r : ℕ}
    {h : (Ω → ℝ) →ₗ[ℝ] Direction}

structure Reporting (q : Law Ω) (s : Finset I) (p : I → ℝ) (Y : I → Ω → ℝ) : Prop where
  nonneg : ∀ i ∈ s, ∀ x, 0 ≤ Y i x
  total : ∀ x, ∑ i ∈ s, Y i x = 1
  mass : ∀ i ∈ s, q.mean (Y i) = p i

omit [Fintype Ω] in
theorem observe {v : Direction} (hi : i ≤ k) : |coeff i v| ≤ testNorm k 1 v := by
  simpa only [realNorm_eq,abs_one,one_pow,mul_one] using coeff_le_radius realNorm k 1 hi v

variable (hy : Reporting q s p Y)
include hy

theorem Reporting.power (hZ : 0 ≤ Z) (ha : ∀ i ∈ s, ∀ x, |a i x| ≤ Z*Y i x)
    (hi : i ≤ k) (v : I → Direction) (r : ℕ) (x : Ω) :
    |(∑ t ∈ s, coeff i (v t) • a t) x|^r ≤
      Z^r * ∑ t ∈ s, Y t x * testNorm k 1 (v t)^r := by
  have hh := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (t := s) (w := fun t => Y t x)
    (fun t ht => hy.nonneg t ht x) (hy.total x) (fun t _ => apply_nonneg (testNorm k 1) (v t))
  simp only [smul_eq_mul] at hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (pow_nonneg hZ r))
  rw [← mul_pow,Finset.sum_apply,mul_sum]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans ?_) _
  refine sum_le_sum fun t ht => ?_
  rw [Pi.smul_apply,smul_eq_mul,abs_mul]
  exact (mul_le_mul (observe hi) (ha t ht x) (abs_nonneg _) (apply_nonneg ..)).trans_eq (by ring)

theorem Reporting.moment (hZ : 0 ≤ Z) (hD : 0 ≤ D)
    (ha : ∀ i ∈ s, ∀ x, |a i x| ≤ Z*Y i x)
    (hv : ∑ t ∈ s, p t * testNorm k 1 (v t)^r ≤ D^r) (hi : i ≤ k) :
    Moment q r (Z*D) (∑ t ∈ s, coeff i (v t) • a t) := by
  refine ⟨mul_nonneg hZ hD,(q.mean_mono (hy.power hZ ha hi v r)).trans ?_⟩
  rw [q.mean_const_mul,mul_pow]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hv) (pow_nonneg hZ r)
  change (∑ x, q.mass x * ∑ t ∈ s, Y t x * testNorm k 1 (v t)^r) = _
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  rw [← sum_mul,← hy.mass t ht]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Residue
end
