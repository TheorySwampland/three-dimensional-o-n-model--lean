module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Harmonic.Center
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Coupling.Blend

/-! Quadratic endpoint of the two-plane phase difference. We
retain the exponent as a parameter in the passage from the centered
easy-plane reading to every traceless quadratic coordinate reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic

open Filter PhaseDiagram
open Five.Harmonic (Upper second imaginary fourth easy outside eighth)
open Moderate.Coupling (Distinct)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {β q : ℝ} {u v a b c d : Fin N}

def endpoint (a b c d : Fin N) (k : ℕ) (s : Spin N) : ℝ :=
  (coord a b s ^ k * conj (coord c d s ^ k)).re

theorem easy_upper (hp : Four.PressureBound β u v) : Upper β Four.r (easy u v) := by
  have hf : Continuous (easy u v) := Moderate.Site.continuous_planar.sub continuous_const
  refine Upper.of_small (by norm_num [Four.r]) hf ?_
  obtain ⟨C, hC, h⟩ := hp
  refine ⟨C, hC, fun t ht ht' => ?_⟩
  filter_upwards [h t ht ht'] with k hk
  exact (Real.log_le_iff_le_exp (Five.Harmonic.moment_pos hf _ _ _)).mp hk

theorem rotate_easy (h : Upper β q (easy u v)) (huv : u ≠ v) (hab : a ≠ b) :
    Upper β q (easy a b) := by
  obtain ⟨U, hU⟩ := Moderate.Closure.exists_rotation hab huv
  refine (h.rotate U).congr fun s => ?_
  change U s.val u ^ 2 + U s.val v ^ 2 - 2 / N = _
  rw [(hU _).1, (hU _).2]
  rfl

theorem negate_easy (hN : 4 ≤ N.val) (h : Upper β q (easy u v)) (huv : u ≠ v) (hab : a ≠ b) :
    Upper β q (fun s => -easy a b s) := by
  have hc : 1 < (outside a b).card := by rw [Five.Harmonic.outside_card hab]; omega
  have ht : 0 < 2 * ((outside a b).card - 1 : ℝ) :=
    mul_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hc))
  have he := Upper.sum (outside a b)
    (fun i s => ∑ j ∈ (outside a b).erase i, easy i j s)
    (fun i _ => Upper.sum _ (easy i) fun j hj => rotate_easy h huv (Finset.ne_of_mem_erase hj).symm)
  refine (he.scale (inv_pos.mpr ht)).congr fun s => ?_
  rw [Five.Harmonic.easy_outside hab]
  exact inv_mul_cancel_left₀ ht.ne' _

theorem second_upper (hN : 4 ≤ N.val) (h : Upper β q (easy u v)) (huv : u ≠ v) (hab : a ≠ b) :
    Upper β q (second a b) := by
  have hc : 0 < (outside a b).card := by rw [Five.Harmonic.outside_card hab]; omega
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
  obtain ⟨hib, hia, _⟩ : i ≠ b ∧ i ≠ a ∧ i ∈ Finset.univ := by
    simpa only [outside, Finset.mem_erase] using hi
  refine ((rotate_easy h huv hia.symm).add (negate_easy hN h huv hib.symm)).congr fun s => ?_
  simp only [second, easy, Moderate.planar]
  ring

theorem imaginary_upper (hN : 4 ≤ N.val) (h : Upper β q (easy u v)) (huv : u ≠ v)
    (hab : a ≠ b) : Upper β q (imaginary a b) :=
  ((second_upper hN h huv hab).rotate (eighth hab)).congr (Five.Harmonic.second_eighth hab)

theorem first (hN : 4 ≤ N.val) (hp : Four.PressureBound β u v) (huv : u ≠ v)
    (hd : Distinct a b c d) : Upper β Four.r (endpoint a b c d 1) := by
  have h := easy_upper hp
  have h₁ := imaginary_upper hN h huv hd.ac
  have h₂ := imaginary_upper hN h huv hd.bd
  refine ((h₁.add h₂).scale (by norm_num : (0 : ℝ) < 1/2)).congr fun s => ?_
  simp [endpoint, imaginary, coord]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Harmonic
end
