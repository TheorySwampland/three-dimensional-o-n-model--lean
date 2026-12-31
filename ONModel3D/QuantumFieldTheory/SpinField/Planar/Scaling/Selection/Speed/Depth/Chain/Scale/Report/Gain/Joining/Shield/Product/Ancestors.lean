module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Expansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The loss per leaf is fixed before the ancestor count. For a fixed
count coefficient, shrink only the perturbation radius. The lattice
approximation can then be made separately on each finite table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open UniqueCFT.Report (Law)
open Real (exp log)
open Filter
open scoped Topology

namespace Letter

theorem uniform_power {B χ : ℝ} (hB : 0 < B) (hχ : 0 ≤ χ) :
    ∃ D ≥ (0:ℝ), ∀ M : ℕ, ∃ δ > (0:ℝ),
      ∀ {A : Type} [Fintype A] {ι : Type*} {l : Filter ι}
        {p q : Law A} {P Q : ι → Law A} {k : ℕ}, 1 ≤ k →
      (∀ g : A → ℝ, (∀ x, g x ∈ Set.Icc 0 1) →
        ∃ (n : ℕ) (t : ℝ), n ≤ M*k ∧ t ≤ δ ∧ Expansion (B * (q.mean g)^χ) n t (p.mean g)) →
      (∀ x, Tendsto (fun i => (P i).mass x) l (𝓝 (p.mass x))) →
      (∀ x, Tendsto (fun i => (Q i).mass x) l (𝓝 (q.mass x))) →
      ∀ᶠ i in l, Power (P i) (Q i) (exp (D*k)) χ := by
  let C := 2*B*2^χ
  have hc : 0 < C := by unfold C; positivity
  refine ⟨|log C|+1,by positivity,fun M => ⟨1/(1+(M:ℝ)),by positivity,?_⟩⟩
  intro A _ ι l p q P Q k hk hex hp hq
  have h : Power p q (B * exp k) χ := by
    apply Power.of_expansion hB.le
    intro g hg
    obtain ⟨n,t,hn,ht,h⟩ := hex g hg
    refine ⟨n,t,?_,h⟩
    refine (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg n)).trans ?_
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    have hx : (n:ℝ) ≤ M*(k:ℝ) := by exact_mod_cast hn
    exact hx.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Nat.cast_nonneg _))
  apply h.eventually (by positivity) hχ hp hq
  have ht : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  calc
    2*(B*exp k)*2^χ = C * exp k := by unfold C; ring
    _ = exp (log C + k) := by rw [Real.exp_add,Real.exp_log hc]
    _ ≤ _ := Real.exp_le_exp.mpr (by
      rw [add_mul,one_mul]
      exact add_le_add (le_trans (le_abs_self _) (le_mul_of_one_le_right (abs_nonneg _) ht)) le_rfl)

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
