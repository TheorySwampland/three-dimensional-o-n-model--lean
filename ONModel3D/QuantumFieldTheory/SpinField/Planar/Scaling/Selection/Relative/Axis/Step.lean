module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Balance

/-! On every observed jet the first variation of one step is
unipotent. The nilpotence exponent depends only on the retained
order. All matrix entries come from the same quotient reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis

open Terminal Measured Module MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail maximal_series)

variable {ι : Type} {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

def derivative (j i : ι) : Jet ℂ n :=
  (ψ (read F M (pderiv j (F i)))).val

theorem constant_derivative
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) (j i : ι) :
    Jet.constant ℂ n (derivative ψ j i) = 0 := by
  have he : read F M (pderiv j (F i) ^ (M+1)) = 0 :=
    read_tail F M (Ideal.pow_mem_pow (maximal_series.mpr (hd i j)) _)
  rw [map_pow] at he
  have hz := congrArg ψ he
  rw [map_pow,map_zero] at hz
  have h : derivative ψ j i ^ (M+1) = 0 := congrArg Subtype.val hz
  exact eq_zero_of_pow_eq_zero (by rw [← map_pow,h,map_zero] :
    (Jet.constant ℂ n (derivative ψ j i)) ^ (M+1) = 0)

variable [Fintype ι]

def advance : Operator ι n := 1 + columns (derivative ψ)

theorem nilpotent (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0) :
    (advance ψ - 1)^(n+1) = 0 := by
  rw [advance,add_sub_cancel_left]
  let I := RingHom.ker (Jet.constant ℂ n).toRingHom
  have mem (i j : ι) : derivative ψ j i ∈ I := constant_derivative ψ hd j i
  have hp (v : Column ι n) (k : ℕ) (i : ι) :
      ((columns (derivative ψ))^k) v i ∈ I^k := by
    induction k generalizing i with
    | zero => rw [pow_zero I,Ideal.one_eq_top]; exact Submodule.mem_top
    | succ k ih =>
      rw [pow_succ' (columns (derivative ψ)) k,mul_apply_eq_comp,columns_apply,pow_succ I]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul (ih j) (mem i j)
  apply LinearMap.ext
  intro v
  funext i
  have hz := hp v (n+1) i
  rw [show I^(n+1) = ⊥ from Jet.constant_nil ℂ n] at hz
  exact hz

variable [DecidableEq ι]

def unit (i : ι) : Column ι n := Pi.single i 1

theorem advance_unit (i : ι) :
    advance ψ (unit i) = unit i + derivative ψ i := by
  funext j
  simp only [advance,LinearMap.add_apply,one_apply_eq_self,Pi.add_apply,columns_apply]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unit]
  intro k _ hki
  simp [unit,Pi.single_eq_of_ne hki]

def pair (B : ι → ι → Jet ℂ n) : Column ι n →ₗ[ℝ] Column ι n →ₗ[ℝ] Jet ℂ n :=
  LinearMap.mk₂ ℝ (fun u v => ∑ i, ∑ j, u i * v j * B i j)
    (by intros; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,smul_mul_assoc,Finset.smul_sum])
    (by intros; simp only [Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp only [Pi.smul_apply,mul_smul_comm,smul_mul_assoc,Finset.smul_sum])

theorem pair_left (B : ι → ι → Jet ℂ n) (i : ι) (v : Column ι n) :
    pair B (unit i) v = ∑ j, B i j * v j := by
  change (∑ k, ∑ j, unit (n := n) i k * v j * B k j) = _
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact Finset.sum_congr rfl fun j _ => by simp [unit,mul_comm]
  intro k _ hki
  simp [unit,Pi.single_eq_of_ne hki]

theorem pair_right (B : ι → ι → Jet ℂ n) (i : ι) (v : Column ι n) :
    pair B v (unit i) = ∑ j, B j i * v j := by
  change (∑ j, ∑ k, v j * unit (n := n) i k * B j k) = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [unit,mul_comm]
  intro k _ hki
  simp [unit,Pi.single_eq_of_ne hki]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Axis
end
