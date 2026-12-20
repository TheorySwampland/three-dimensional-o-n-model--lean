module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Multiplier
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Walk.Zero
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Pairing

/-! Fourier representation of the single-site heat potential. With the
lazy multiplier the prefactor is 1/12, ising-ii/random.md, lines 116–132. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk

open Filter
open scoped Topology

open MeasureTheory Real Infrared Module.End
open scoped InnerProductSpace

variable {N : ℕ+}

theorem heat_single (v : SpinSpace N) (j : ℕ) (x : Site) :
    (heat ^ j) (Finsupp.single 0 v) x = coefficient j x • v := by
  induction j generalizing x with
  | zero =>
    have h : coefficient 0 x = if x = 0 then 1 else 0 := by
      simp only [coefficient,mode,pow_zero,one_mul,integral_wave]
    rw [pow_zero,one_apply_eq_self,h]
    by_cases hx : x = 0 <;> simp [hx]
  | succ j ih =>
    rw [pow_succ',mul_apply_eq_comp,heat_shift,coefficient_succ]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,Finsupp.finsetSum_apply,relocate_apply,
      sub_neg_eq_add,ih,add_smul,mul_smul,Finset.sum_smul]

theorem potential_single (v : SpinSpace N) (n : ℕ) :
    potential n (Finsupp.single 0 v) 0 =
      ((12:ℝ)⁻¹ * ∑ j ∈ Finset.range n, lazyMoment j) • v := by
  simp only [potential,Finsupp.smul_apply,Finsupp.finsetSum_apply,
    heat_single,coefficient_zero,mul_smul,Finset.sum_smul]

theorem pair_single (v : SpinSpace N) (hv : ‖v‖ = 1) (n : ℕ) :
    pair (Finsupp.single 0 v) (potential n (Finsupp.single 0 v)) =
      (12:ℝ)⁻¹ * ∑ j ∈ Finset.range n, lazyMoment j := by
  simp [pair,Finsupp.sum_single_index,potential_single,real_inner_smul_right,hv]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Walk
end
