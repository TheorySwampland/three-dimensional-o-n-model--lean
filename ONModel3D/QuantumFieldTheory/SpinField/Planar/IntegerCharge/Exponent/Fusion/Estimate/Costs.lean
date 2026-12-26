module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Green
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Small
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Zone
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Direct
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate.Strict

/-! A common set of four-point bounds controls the two-cluster comparison.
At distinct positions the auxiliary values on same-sign diagonals never
enter any of the bounds. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate

open Scaling Scaling.Collision QFTInfra.Foundation
open Gram (f physical)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {H s t R C : ℝ} {P Q T U : Pair}

theorem costs (h : Quad.Data ν S z μ Δ α) (hb : Book ν z Δ α C)
    (hz : Zone H s t R P Q T U) (hc : Clear t T U) :
    Gram.Costs (padded ν z) P Q T U (cap Δ s) (cap Δ t) (cap Δ R)
      (ratio Δ H) (left Δ α C s P) (right Δ α C H t R Q) := by
  have hpq := (hz.cross.cross hz.remote).1
  refine ⟨relax (strict h hb hz), (g_lower h hz.remote hz.scale hpq hz.anchor).le,
    direct h hb hz, ?_, ?_⟩
  · exact fun _ hu _ hi => (g_le h hz.middle (hc.gap hu hi)).le
  · exact fun _ hu _ hi => returning h hb hz hc hu hi

theorem costs_raw {a b c K L M : ℝ} (hi : Gram.Distinct P Q T U)
    (hc : Gram.Costs (padded ν z) P Q T U a b c K L M) :
    Gram.Costs (physical ν z) P Q T U a b c K L M := by
  have hf (X Y : Pair) (hx : X.1 ≠ X.2) (hy : Y.1 ≠ Y.2) :
      f (physical ν z) X Y = f (padded ν z) X Y := by
    change _ = Quad.F ν z X.1 X.2 Y.1 Y.2
    rw [Quad.F, ite_eq_right (not_or.mpr ⟨hx,hy⟩)]
    rfl
  simp [Gram.Distinct] at hi
  have hp : P.1 ≠ P.2 := by grind
  have hq : Q.1 ≠ Q.2 := by grind
  have ht : T.1 ≠ T.2 := by grind
  have hu : U.1 ≠ U.2 := by grind
  refine ⟨⟨hc.inner, ?_, ?_, ?_, ?_, ?_, hc.pair, hc.small⟩, hc.outer, ?_, hc.inter, ?_⟩
  · rw [hf P T hp ht]
    exact hc.near
  · rw [hf Q U hq hu]
    exact hc.far
  · intro i hi'
    rw [hf P (T.1,i) hp (by simp at hi'; grind)]
    exact hc.left i hi'
  · rw [hf Q T hq ht]
    exact hc.right
  · intro u hu' i hi'
    have hne : u ≠ i := by simp at hu' hi'; grind
    rw [hf Q (u,i) hq hne, hf Q (i,u) hq hne.symm]
    exact hc.both u hu' i hi'
  · rw [hf P Q hp hq]
    exact hc.direct
  · intro u hu' i hi'
    have hpi : P.1 ≠ i := by simp at hi'; grind
    have hqu : Q.1 ≠ u := by simp at hu'; grind
    have hr := hc.charge u hu' i hi'
    refine ⟨?_, ?_, ?_⟩
    · rw [hf (P.1,i) (Q.1,u) hpi hqu]
      exact hr.close_far
    · rw [hf P (Q.1,u) hp hqu]
      exact hr.close
    · rw [hf (P.1,i) Q hpi hq]
      exact hr.remote

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Estimate
