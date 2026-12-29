module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Test

/-! Transfer a single step on the marked columns using only the finitely
many generator insertions below the truncation order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal UniqueCFT.Rigidity
open UniqueCFT.Rigidity.Arc (Jet inducedGroup inducedSpace inducedComplete)
open scoped Topology

variable {ι : Type} [Fintype ι] {n : ℕ} {τ : ℝ}
    {U : Operator ι n} {G : ℕ → Table ι (Jet ℂ n)} {K : ι → Column ι n}

def Marked (τ : ℝ) (U : Operator ι n) (K : ι → Column ι n) (G : ℕ → Table ι (Jet ℂ n)) : Prop :=
  let D := Axis.rate τ U
  ∀ i j, ∀ a b : ℕ, a+b < n → ∀ L : Dual ℂ (Jet ℂ n),
    Tendsto (fun s => L (Axis.pair (G s) ((D^(a+1)) (K i)) ((D^b) (K j)) -
      Axis.pair (G s) ((D^a) (K i)) ((D^(b+1)) (K j)))) atTop (𝓝 0)

private theorem powers (h : Marked τ U K G) (i j : ι) (L : Dual ℂ (Jet ℂ n))
    (k a : ℕ) (hk : a+k ≤ n) :
    let D := Axis.rate τ U
    Tendsto (fun s => L (Axis.pair (G s) ((D^(a+k)) (K i)) (K j) -
      Axis.pair (G s) ((D^a) (K i)) ((D^k) (K j)))) atTop (𝓝 0) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.add_zero,pow_zero,one_apply_eq_self,sub_self,map_zero]
    exact tendsto_const_nhds
  | succ k ih =>
    have ht := (ih (a+1) (by omega)).add (h i j a k (by omega) L)
    rw [zero_add] at ht
    refine ht.congr fun s => ?_
    rw [← map_add,sub_add_sub_cancel,show a+1+k = a+(k+1) by omega]

theorem Marked.transfer (h : Marked τ U K G) (ht : τ ≠ 0) (hn : (U-1)^(n+1) = 0)
    (i j : ι) (L : Dual ℂ (Jet ℂ n)) :
    Tendsto (fun s => L (Axis.pair (G s) (U (K i)) (K j) -
      Axis.pair (G s) (K i) (U (K j)))) atTop (𝓝 0) := by
  let _ := inducedGroup (Column ι n)
  let _ := inducedSpace (Column ι n)
  let _ := inducedComplete (Column ι n)
  let R := (U.restrictScalars ℝ).toContinuousLinearMap
  let D := Ward.generator τ (n+1) R
  have hp (k : ℕ) (x : Column ι n) : ((R-1)^k) x = ((U-1)^k) x := by
    induction k with
    | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ' (R-1) k,pow_succ' (U-1),mul_apply_eq_comp,mul_apply_eq_comp,ih]
      rfl
  have hz : (R-1)^(n+1) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [hp,hn,LinearMap.zero_apply,zero_apply]
  have hd : D^(n+1) = 0 := by
    have hv : (1-R)^(n+1) = 0 := by
      rw [← neg_sub,← neg_one_smul ℝ (R-1),smul_pow,hz,smul_zero]
    rw [show D = Ward.generator τ (n+1) R from rfl,Ward.generator,smul_pow,
      Ward.logStep,neg_pow,Ward.primitive_nilpotent hv,mul_zero,smul_zero]
  have hu (k : ℕ) (hk : k ∈ Finset.range (n+1)) :
      Tendsto (fun s => L (Axis.pair (G s) ((D^k) (K i)) (K j) -
        Axis.pair (G s) (K i) ((D^k) (K j)))) atTop (𝓝 0) := by
    have he := powers h i j L k 0 (by simpa only [zero_add] using Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    simp only [zero_add,pow_zero,one_apply_eq_self] at he
    have heq (v : Column ι n) : (D^k) v = ((Axis.rate τ U)^k) v := by
      clear he hk
      induction k with
      | zero => rw [pow_zero,pow_zero,one_apply_eq_self,one_apply_eq_self]
      | succ k ih =>
        rw [pow_succ' D k,pow_succ' (Axis.rate τ U) k,mul_apply_eq_comp,mul_apply_eq_comp,ih]
        rfl
    simp only [heq]
    exact he
  let c := fun k : ℕ => (k.factorial:ℝ)⁻¹ * τ^k
  have hh := tendsto_finsetSum (Finset.range (n+1)) fun k hk => (hu k hk).const_smul (c k)
  simp only [smul_zero,Finset.sum_const_zero] at hh
  refine hh.congr fun s => ?_
  have he := Ward.generator_step ht hz
  change Ward.flow D τ = R at he
  change _ = L (Axis.pair (G s) (R (K i)) (K j) - Axis.pair (G s) (K i) (R (K j)))
  rw [← he,Ward.flow_polynomial hd]
  simp only [sum_apply,smul_apply,map_sum,map_smul,
    LinearMap.sum_apply,LinearMap.smul_apply,map_sub,Finset.sum_sub_distrib,
    LinearMap.map_smul_of_tower,smul_sub,c]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
