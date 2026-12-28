module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Family
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Radius
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Only even separated words of length at least four remain after
the axis equality. Reflection of both colors removes all odd orders.
There is no assumption on a contact contribution at any order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Orbit

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ : FieldLaw 2}
    {ρ : Measure ℝ} {w : ℝ → ℝ} {η Δ r : ℝ}

def Higher (μ : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ k : ℕ, 4 ≤ k → Even k → ∀ (l : Fin k → Fin 2) (x : Config 2 k), Function.Injective x →
    ∀ r : Spacing, Magnetic.kernel μ k l (r.val • x) =
      r.val ^ (-(k : ℝ) * Δ) * Magnetic.kernel μ k l x

private theorem pair_scale (h : ∀ i j : Fin 2, ∀ x y : Point 2, x ≠ y →
      Magnetic.kernel μ 2 ![i, j] ![x, y] =
        if i = j then line μ 1 * powerKernel Δ x y else 0)
    (l : Fin 2 → Fin 2) (x : Config 2 2) (hx : Function.Injective x) (r : Spacing) :
    Magnetic.kernel μ 2 l (r.val • x) = r.val ^ (-(2 : ℝ) * Δ) * Magnetic.kernel μ 2 l x := by
  have he : l = ![l 0, l 1] := by funext i; fin_cases i <;> rfl
  have hv : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
  have hu : r.val • x = ![r.val • x 0, r.val • x 1] := by funext i; fin_cases i <;> rfl
  have hn : x 0 ≠ x 1 := hx.ne (by decide)
  have hr : 0 < r.val := r.property
  rw [he, hu]
  erw [h (l 0) (l 1) _ _ ((smul_right_injective _ hr.ne').ne hn)]
  conv_rhs => rw [hv]
  erw [h (l 0) (l 1) _ _ hn]
  by_cases hl : l 0 = l 1
  · rw [ite_eq_left hl, ite_eq_left hl, powerKernel, powerKernel, ← smul_sub]
    have hs : Interaction.radius (r.val • (x 0 - x 1)) = r.val * Interaction.radius (x 0 - x 1) :=
      Stress.Geometry.radius_smul hr.le _
    rw [hs, Real.mul_rpow hr.le (radius_pos (sub_ne_zero.mpr hn)).le]
    ring
  rw [ite_eq_right hl, ite_eq_right hl, mul_zero]

theorem Growth.scales_of_higher (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    (h : ∀ i j : Fin 2, ∀ x y : Point 2, x ≠ y →
      Magnetic.kernel μ 2 ![i, j] ![x, y] =
        if i = j then line μ 1 * powerKernel Δ x y else 0)
    (hh : Higher μ Δ) : Scales μ Δ := by
  apply hg.scales hν hS hp hμ
  intro k l x hx r
  rcases Nat.even_or_odd k with he | ho
  · by_cases hk : 4 ≤ k
    · exact hh k hk he l x hx r
    have h02 : k = 0 ∨ k = 2 := by obtain ⟨a, ha⟩ := he; omega
    rcases h02 with rfl | rfl
    · have hu : r.val • x = x := by funext i; exact Fin.elim0 i
      simp [hu]
    simpa only [Nat.cast_ofNat] using pair_scale h l x hx r
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hμ
  have hz := Stress.Color.kernel_odd (cluster_orthogonal hν hS hμ) hr.1 hk l ho
  have hi : Function.Injective (r.val • x) := fun _ _ e =>
    hx (smul_right_injective _ r.property.ne' e)
  rw [hz _ hi, hz x hx, mul_zero]

variable [SFinite ρ]

theorem magnetic_equality (hg : Growth ν η) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p)
    (hm : Moment ρ) (hs : Spectrum (axialSpectrum μ) w)
    (hd : Density (profile (axialSpectrum μ) w)) (ha : Comparison ρ (axialSpectrum μ) w)
    (hr : 0 < r) (he : axialReading ρ w (timeAct p r μ) = axialReading ρ w μ) :
    let d := (3 - axialReading ρ w μ) / 2
    1 / 2 + η / 2 ≤ d ∧ d ≤ 3 / 4 - η / 2 ∧ 0 < line μ 1 ∧
      Stress.UnitCovariance (μ.map fun ω => (Real.sqrt (line μ 1))⁻¹ • ω) d ∧
      (Higher μ d → Scales μ d) := by
  rw [axialReading_timeAct hν hS hp hμ hs hd] at he
  obtain ⟨_, hl, hu, hc, h, hv⟩ := ha.magnetic hm hs hd
    (show (0 : ℝ) ≤ 0 from le_rfl) hr he hν hS hp hμ hg (physical hν hS hp hμ).reads
  exact ⟨hl, hu, hc, hv, hg.scales_of_higher hν hS hp hμ h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid
end
