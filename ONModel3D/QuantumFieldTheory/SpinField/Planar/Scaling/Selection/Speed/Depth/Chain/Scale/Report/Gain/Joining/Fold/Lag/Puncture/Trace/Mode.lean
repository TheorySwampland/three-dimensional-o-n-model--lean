module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Scalar.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Actual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The leading real mode is tested on an absolute first moment of the input. The same measured column serves all coefficients of both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace

open Finset WordJet PowerSeries TreeJet
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {V : Kernel Ω I} {D : Scalar.Charge I}
    {e : Group3 → Equiv.Perm I} {H : Fin 2 → J → ℝ} {η M r : ℝ} {n : ℕ}
    {F : Fin 2 → I → Direction}

def Mode (Q : Model Ω) (T : Kernel Ω J) (V : Kernel Ω I) (D : Scalar.Charge I)
    (e : Group3 → Equiv.Perm I) (H : Fin 2 → J → ℝ) (η : ℝ) :=
  ∀ X : Fin 2 → I → ℝ, Wedge.Vector e X → ∀ L ≥ (0:ℝ), (∀ i, D.absMean (X i) ≤ L) →
    ∃ b : ℝ, ∀ i, ∑ o, Q.charge T o * |Q.average T V (X i) o - H i o*b| ≤ η*L

theorem series (h : Mode Q T V D e H η) (hr : 0 < r) (hM : 0 ≤ M)
    (hF : ∀ i, D.mass n r (F i) ≤ M) (hc : ∀ d ≤ n, Wedge.Vector e (fun i z => coeff d (F i z))) :
    ∃ b : Direction, ∀ i, Q.fare T n r (Q.plain T V (F i) - fun o => C (H i o)*b) ≤
      (n+1:ℝ)*(η*M) := by
  have hu (d : ℕ) : ∃ b : ℝ, d ≤ n → ∀ i,
      ∑ o, Q.charge T o * (|coeff d (Q.plain T V (F i) o) - H i o*b| * |r|^d) ≤ η*M := by
    by_cases hd : d ≤ n
    · have hp : 0 < |r|^d := by positivity
      have hv (i : Fin 2) : D.absMean (fun z => coeff d (F i z)) ≤ M / |r|^d := by
        apply (le_div_iff₀ hp).mpr
        refine le_trans ?_ (hF i)
        rw [Scalar.Charge.absMean,Scalar.Charge.mass,Scalar.Charge.mean,Scalar.Charge.mean,sum_mul]
        refine sum_le_sum fun z _ => ?_
        rw [mul_assoc]
        have hz := coeff_le_radius realNorm n r hd (F i z)
        rw [realNorm_eq] at hz
        exact mul_le_mul_of_nonneg_left hz (D.positive z)
      obtain ⟨b,hb⟩ := h _ (hc d hd) _ (div_nonneg hM hp.le) hv
      refine ⟨b,fun _ i => ?_⟩
      simp only [Model.plain,map_sum,coeff_C_mul,← mul_assoc,← sum_mul]
      exact (mul_le_mul_of_nonneg_right (hb i) hp.le).trans_eq
        (by rw [mul_assoc,div_mul_cancel₀ _ hp.ne'])
    exact ⟨0,fun he => (hd he).elim⟩
  choose b hb using hu
  refine ⟨PowerSeries.mk b,fun i => ?_⟩
  simp only [Model.fare,testNorm,radius_eq,realNorm_eq,Pi.sub_apply,map_sub,coeff_C_mul,
    coeff_mk,mul_sum]
  rw [sum_comm]
  refine (sum_le_sum fun d hd => hb d (Nat.le_of_lt_succ (mem_range.mp hd)) i).trans_eq ?_
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace
end
