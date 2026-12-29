module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Susceptibility.Group
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An integrable power of lattice distance. Split the exponent
equally between the three coordinates and use the integer series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility

open Filter Critical

theorem lattice_sum {p : ℝ} (hp : 3 < p) :
    Summable (fun i : Site => (1+‖i‖)^(-p)) := by
  let f (z : ℤ) := (1+‖z‖)^(-(p/3))
  have hp' : 1 < p/3 := by linarith
  have hneg : -(p/3) ≤ 0 := by linarith
  have hf : Summable f := by
    apply (Real.summable_abs_int_rpow hp').of_norm_bounded_eventually
    filter_upwards [eventually_cofinite_ne 0] with z hz
    dsimp only [f]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),← Int.norm_eq_abs]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hz)
      (le_add_of_nonneg_left zero_le_one) hneg
  have hn : 0 ≤ f := fun z => Real.rpow_nonneg (by positivity) _
  let triple (i : Site) := (i 0,i 1,i 2)
  have hi : Function.Injective triple := by
    intro i j h
    obtain ⟨h₀,h₁,h₂⟩ : i 0 = j 0 ∧ i 1 = j 1 ∧ i 2 = j 2 := by
      simpa only [triple,Prod.mk.injEq] using h
    funext k
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
  have hs := (hf.mul_of_nonneg (hf.mul_of_nonneg hf hn hn) hn
    (fun j => mul_nonneg (hn j.1) (hn j.2))).comp_injective hi
  apply Summable.of_nonneg_of_le (fun i => Real.rpow_nonneg (by positivity) _) _ hs
  intro i
  let x := (1+‖i‖)^(-(p/3))
  have hx : 0 ≤ x := Real.rpow_nonneg (by positivity) _
  have hle (j : Fin 3) : x ≤ f (i j) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (add_le_add le_rfl (norm_le_pi_norm i j)) hneg
  have he : (1+‖i‖)^(-p) = x*(x*x) := by
    dsimp only [x]
    rw [← Real.rpow_add (by positivity),← Real.rpow_add (by positivity)]
    ring_nf
  rw [he]
  exact mul_le_mul (hle 0) (mul_le_mul (hle 1) (hle 2) hx (hn _)) (mul_nonneg hx hx) (hn _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Susceptibility
end
