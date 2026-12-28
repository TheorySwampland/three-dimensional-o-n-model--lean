module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record

/-! Identify the cell normalization with the true parallel-bond unit.
The heat mark in the separated limit is the covariance in the current
heated free state, even though the thermal unit uses the critical state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat

open Filter MeasureTheory ProbabilityTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open QFTInfra.Foundation
open Critical (reciprocal)
open scoped Topology

/-- Real part of the outer magnetic character. -/
def cosine (p : Charge Site) : C(SpinConfiguration 2, ℝ) :=
  (NonGaussian.Bridge.Separation.character p).comp NonGaussian.Bridge.Separation.field

theorem cosine_bond (e : LatticeBond) :
    cosine (evaluation e.1 / evaluation (target e)) = bondValue 2 e := by
  ext σ
  rw [bondValue_apply, inner_eq]
  rfl

theorem mark_eq_covariance (ν : ProbabilityMeasure (SpinConfiguration 2)) (p r : Charge Site) :
    mark (readCharge ν) p r = covariance (cosine p) (cosine r) ν.toMeasure := by
  have hi (s : Charge Site) : Integrable (cosine s) ν.toMeasure :=
    (cosine s).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinConfiguration 2) : cosine p σ * cosine r σ =
      (cosine (p*r) σ + cosine (p/r) σ)/2 := by
    let z (i : Site) := point (σ i)
    change re (p z) * re (r z) = (re (p z * r z) + re (p z / r z))/2
    rw [real_mul, real_div]
    ring
  rw [covariance_eq_sub ((cosine p).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))
    ((cosine r).continuous.memLp_of_hasCompactSupport (.of_compactSpace _))]
  simp only [Pi.mul_apply, he, integral_div, integral_add (hi _) (hi _)]
  rfl

variable (ν : ProbabilityMeasure (SpinConfiguration 2))

/-- `T n = n³ p n` exactly pays for the volume of the cell. This
identity also holds under Lean's zero convention for the division. -/
theorem single_eq_bond (n : ℕ) (hn : 0 < n) (p : Charge Site)
    (t u : ℝ) (e : LatticeBond) :
    Lattice.single p (temperature betaChi (Unit.T ν) n t) (Unit.T ν n)⁻¹ e u *
        ((reciprocal n hn).val ^ 3)⁻¹ =
      covariance (cosine p) (bondValue 2 e)
        (freeState (temperature betaChi (Unit.T ν) n (t+u))).toMeasure / Unit.p ν n := by
  rw [Lattice.single, mark_eq_covariance, cosine_bond,
    show temperature betaChi (Unit.T ν) n t - u * (Unit.T ν n)⁻¹ =
      temperature betaChi (Unit.T ν) n (t+u) by
      rw [temperature, temperature, add_div, sub_add_eq_sub_sub, div_eq_mul_inv u]]
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [show (reciprocal n hn).val = (n : ℝ)⁻¹ by rfl, inv_pow, inv_inv,
    Unit.T, mul_inv, div_eq_mul_inv]
  field_simp

/-- A separated limit of actual bond covariances in each direction
supplies the point input on this very realization. -/
theorem point_of_bonds {ℓ : ℕ → ℕ} (hℓ : ∀ j, 0 < ℓ j) {A : ℕ → ℝ}
    {p : ℕ → Charge Site} {t : ℝ} {U : Set (Point 2)} {ρ : ℝ → Point 2 → ℝ}
    (hm : ∀ u : ℝ, 0 ≤ u → ∀ z ∈ U, ∀ i : Fin 3,
      Tendsto (fun j => A j * (covariance (cosine (p j))
        (bondValue 2 (Collision.cell (reciprocal (ℓ j) (hℓ j)) z, i))
        (freeState (temperature betaChi (Unit.T ν) (ℓ j) (t+u))).toMeasure /
        Unit.p ν (ℓ j))) atTop (𝓝 (ρ u z))) :
    DoseLimit.PointLimit betaChi t (Unit.T ν ∘ ℓ) A p
      (fun j => reciprocal (ℓ j) (hℓ j)) U ρ := by
  intro u hu z hz i
  refine (hm u hu z hz i).congr fun j => congrArg (A j * ·) ?_
  exact (single_eq_bond ν (ℓ j) (hℓ j) (p j) t u _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat
