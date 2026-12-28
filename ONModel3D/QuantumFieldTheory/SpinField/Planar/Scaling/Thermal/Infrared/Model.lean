module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Heated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Start

/-! The heated-field form of the infrared estimate. Its inputs concern
the walls or individual radial limits, before any iteration of a
covariance bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal

open Critical Collision Filter Infrared

variable {ν : State} {S : LatticeFamily} {p : RealTest}
  {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}
  {G d : ℝ → ℝ} {H A : Dipole} {m : ℝ → ℝ → ℝ} {α D : ℝ}

/-- Assemble the two moving-row limits and the starting bounds on
one heated law. Only the fixed-ratio wall and outer word estimates
are needed on the original law. -/
theorem HeatedLimit.line (h : HeatedLimit ν S p T q u Q P)
    (hS : IsRawField S) (hT : Tendsto T atTop atTop) (hq : 0 < q)
    (hH : H.Admissible) (hA : A.Admissible) (hG : ∀ s, 0 < s → 0 < G s)
    (hα : 0 < α) (hd : ∀ s, 1 ≤ s → d s ≤ 11/4)
    (hc : Compact P G d) (hp : Projection P G d m H A α)
    (ht : Transfer P G d m α) (hr : Coupled P G d H A α)
    (hD : 1 ≤ D) (hm : WallBound m D)
    (hw : ∀ r, 1 ≤ r → ∀ s, r ≤ s →
      Infrared.covariance P G H A r s ≤ D * m r s ∧ m r (2*s) ≤ D * m r s) :
    Line α d m (Infrared.covariance P G H A) := by
  refine ⟨hα, hd, Comparison.of_wall hα.le hd hD ?_, hp.moving hc,
    start_of_transfer hc hα hd hG hm ht hr⟩
  intro r hr s hs
  have hr₀ := zero_lt_one.trans_le hr
  have hs₀ := hr₀.trans_le hs
  exact ⟨h.covariance_nonneg hS hT hq hH hA hr₀ hs₀ (hG _ hr₀).le (hG _ hs₀).le,
    hw r hr s hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal
