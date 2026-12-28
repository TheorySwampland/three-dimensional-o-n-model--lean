module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Axis.Transport

/-! A finite logarithm for the actual increment of a measured
period. It agrees with that increment on every vector whose image
lies in the highest jet layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Terminal Module Finset
open UniqueCFT.Rigidity.Arc (Jet)

variable {ι : Type} {n : ℕ} {D : Operator ι n} {v : Column ι n}

def log (D : Operator ι n) : Operator ι n :=
  -∑ j ∈ range (n+1), ((1:ℝ)/((j:ℝ)+1)) • (-D)^(j+1)

theorem log_apply (h : D (D v) = 0) : log D v = D v := by
  rw [log,LinearMap.neg_apply,LinearMap.sum_apply,Finset.sum_eq_single_of_mem 0
    (mem_range.mpr (Nat.succ_pos _))]
  · simp
  rintro (_|j) _ hj
  · exact False.elim (hj rfl)
  rw [LinearMap.smul_apply,show j.succ+1 = j+2 by omega,pow_add (-D) j 2,
    mul_apply_eq_comp,pow_two,mul_apply_eq_comp,LinearMap.neg_apply,LinearMap.neg_apply,
    map_neg D (D v),h,neg_zero,neg_zero,map_zero,smul_zero]

theorem log_infinitesimal (hd : Infinitesimal D) : Infinitesimal (log D) := by
  intro v i
  rw [log,LinearMap.neg_apply,LinearMap.sum_apply,Pi.neg_apply,Finset.sum_apply,
    map_neg,map_sum,neg_eq_zero]
  refine sum_eq_zero fun j _ => ?_
  have hsm (t : ℝ) (w : Jet ℂ n) :
      Jet.constant ℂ n (t • w) = t • Jet.constant ℂ n w :=
    ((Jet.constant ℂ n).toLinearMap.restrictScalars ℝ).map_smul t w
  rw [LinearMap.smul_apply,Pi.smul_apply,hsm,pow_succ' (-D) j,mul_apply_eq_comp,
    LinearMap.neg_apply,Pi.neg_apply,map_neg,hd,neg_zero,smul_zero]

variable [Fintype ι]

theorem nilpotent (hd : Infinitesimal D) : D^(n+1) = 0 := by
  classical
  let I := RingHom.ker (Jet.constant ℂ n).toRingHom
  have he (w : Column ι n) : w = ∑ i, w i • (Pi.single i 1 : Column ι n) := by
    funext j
    rw [Finset.sum_apply,sum_eq_single_of_mem j (mem_univ _)]
    · simp
    intro i _ h
    rw [Pi.smul_apply,Pi.single_eq_of_ne h.symm,smul_zero]
  have hp (v : Column ι n) (k : ℕ) (i : ι) : (D^k) v i ∈ I^k := by
    induction k generalizing i with
    | zero => rw [pow_zero I,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ' D k,mul_apply_eq_comp,he ((D^k) v),map_sum,Finset.sum_apply,pow_succ I]
      exact Ideal.sum_mem _ fun j _ => by
        rw [map_smul]
        exact Ideal.mul_mem_mul (ih j) (show D (Pi.single j 1) i ∈ I from hd _ _)
  apply LinearMap.ext
  intro v
  funext i
  have hz := hp v (n+1) i
  rw [show I^(n+1) = ⊥ from Jet.constant_nil ℂ n] at hz
  exact hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
