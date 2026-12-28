module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Bond

/-! Identify the four-insertion point kernel with the response to the
outer magnetic word, using the actual outer mean before passing to the
limit. The mean in this identity is at the temperature of the row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge)
open Infrared (Dipole)
open scoped Topology

def word (p : Pair) : Charge Site := evaluation p.1 / evaluation p.2

theorem realPair_eq (p : Pair) (σ : SpinConfiguration 2) :
    realPair p σ = cosine (word p) σ := by
  change _ = XY.re (point (σ p.1) / point (σ p.2))
  rw [XY.re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
  rfl

theorem covariance_eq (ν : State) (p q : Pair) :
    covariance ν p q = mark (readCharge ν) (word q) (word p) := by
  have hi (s : Charge Site) : Integrable (cosine s) ν.toMeasure :=
    (cosine s).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hprod : Integrable (fun σ => cosine (word p) σ * cosine (word q) σ) ν.toMeasure :=
    ((cosine _).continuous.mul (cosine _).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [covariance, product, centered, realPair_eq, sub_mul]
  rw [integral_sub hprod ((hi _).const_mul _), integral_const_mul,
    mark_eq_covariance, ProbabilityTheory.covariance_comm,
    ProbabilityTheory.covariance_eq_sub
      ((cosine _).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
      ((cosine _).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))]
  rfl

def external (ν : State) (z : UnitFn) (a s : Spacing) (u : Position) : ℝ :=
  (z a).val ^ 2 * readCharge ν (word (index (mesh a s) u))

def response (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape) : ℝ :=
  (z a).val ^ 2 * Angle.response (readCharge ν)
    (word (index (mesh a s) u.2)) (word (index (mesh a r) u.1))

theorem factor (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape)
    (h : external ν z a s u.2 ≠ 0) :
    value ν z a r s u = external ν z a s u.2 * response ν z a r s u := by
  have hp := right_ne_zero_of_mul h
  unfold value external response Angle.response Angle.pair
  rw [covariance_eq, mark, mul_mul_mul_comm ((z a).val ^ 2) _ ((z a).val ^ 2),
    mul_sub (readCharge ν _), mul_div_cancel₀ _ hp, ← pow_add]

variable {ν : ℕ → State} {z : UnitFn} {a : ℕ → Spacing} {r s : Spacing}
  {H A : Dipole} {G : ℝ → ℝ} {V : Shape → ℝ}

/-- The separated magnetic data needed at one pair of radii. -/
structure Magnetic (ν : ℕ → State) (z : UnitFn) (a : ℕ → Spacing) (r s : Spacing)
    (H A : Dipole) (G : ℝ → ℝ) (V : Shape → ℝ) : Prop where
  mean : ∀ u ∈ region H A, Tendsto (fun p : ℕ × Shape =>
    external (ν p.1) z (a p.1) s p.2.2) (atTop ×ˢ 𝓝 u) (𝓝 (G (s.val * separation u)))
  word : ∀ u ∈ region H A, Tendsto (fun p : ℕ × Shape =>
    response (ν p.1) z (a p.1) r s p.2) (atTop ×ˢ 𝓝 u) (𝓝 (V u))

theorem Magnetic.pointLimit (h : Magnetic ν z a r s H A G V)
    (hg : ∀ u ∈ region H A, 0 < G (s.val * separation u)) :
    PointLimit ν z a r s H A (fun u => G (s.val * separation u) * V u) := by
  intro u hu
  refine ((h.mean u hu).mul (h.word u hu)).congr' ?_
  filter_upwards [(h.mean u hu).eventually_const_lt (hg u hu)] with p hp
  exact (factor _ _ _ _ _ _ hp.ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
