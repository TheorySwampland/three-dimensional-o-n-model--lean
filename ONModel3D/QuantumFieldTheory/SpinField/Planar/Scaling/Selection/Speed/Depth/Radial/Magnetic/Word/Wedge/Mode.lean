module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Physical
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A real first-mode estimate for two colors gives a single formal scalar for the two components. Use the same mode for every coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open WordJet.Refine (wedge)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

open Recovery.Letter.Restart.Symmetry (Group3)
variable {e : Group3 → Equiv.Perm I} {H : Fin 2 → J → ℝ} {F G : Fin 2 → I → Direction}

def Vector (e : Group3 → Equiv.Perm I) (X : Fin 2 → I → ℝ) : Prop :=
  ∀ g : Group3, g.1 = 1 → ∀ i z, X (g.2.perm i) (e g z) = g.2.sign i * X i z

def Mode (Q : Model Ω) (T : Kernel Ω J) (P : Kernel Ω I)
    (e : Group3 → Equiv.Perm I) (H : Fin 2 → J → ℝ) (η : ℝ) : Prop :=
  ∀ X : Fin 2 → I → ℝ, Vector e X → ∀ M : ℝ, 0 ≤ M → (∀ i z, |X i z| ≤ M) →
    ∃ b : ℝ, ∀ i,
      ∑ o, Q.charge T o * |(∑ z, Q.conditional T P o z * X i z) - H i o*b| ≤ η*M

theorem Mode.series (h : Mode Q T P e H η) (hr : 0 < r)
    (hM : 0 ≤ M) (hF : ∀ i z, testNorm n r (F i z) ≤ M)
    (hc : ∀ d ≤ n, Vector e (fun i z => coeff d (F i z))) :
    ∃ b : Direction, ∀ i, Q.fare T n r (Q.plain T P (F i) - fun o => C (H i o)*b) ≤
      (n+1:ℝ)*(η*M) := by
  have hu (d : ℕ) : ∃ b : ℝ, d ≤ n → ∀ i,
      ∑ o, Q.charge T o * (|coeff d (Q.plain T P (F i) o) - H i o*b| * |r|^d) ≤ η*M := by
    by_cases hd : d ≤ n
    · have hp : 0 < |r|^d := by positivity
      have hv (i : Fin 2) (z : I) : |coeff d (F i z)| ≤ M / |r|^d := by
        apply (le_div_iff₀ hp).mpr
        have hw := coeff_le_radius realNorm n r hd (F i z)
        rw [realNorm_eq] at hw
        exact hw.trans (hF i z)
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

theorem plain_norm (hχ : 0 ≤ χ) {a : Equiv.Perm I} (hc : Expense.Contracts Q T P a χ)
    (ho : ∀ o, 0 < Q.charge T o) (hf : Expense.Signed f n a)
    (h : ∀ i, testNorm n r (f i) ≤ M) :
    Q.fare T n r (Q.plain T P f) ≤ χ*M := by
  unfold Model.fare
  refine (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (hc.plain hf r o) (ho o).le).trans ?_
  simp_rw [mul_left_comm (Q.charge T _) χ]
  rw [← mul_sum,average Q T P ho]
  refine mul_le_mul_of_nonneg_left ((sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (Q.charge_nonneg ..)).trans_eq ?_) hχ
  rw [← sum_mul,Q.charge_total,one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
