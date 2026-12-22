module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone.Count

/-! An ordered sample of labels at each site contributes a falling
factorial. Normalized by the initial number of labels this is at most
one and converges to the prescribed power of the remaining radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone

open Filter
open scoped Topology
variable {I : Type} [Fintype I] {m : ℕ} {n q : I → ℕ} {i : I}

def factor (m n k : ℕ) := (n.descFactorial k : ℝ) / (m:ℝ)^k

def falling (m : ℕ) (n q : I → ℕ) := ∏ i, factor m (n i) (q i)

theorem falling_zero (m : ℕ) (n : I → ℕ) : falling m n 0 = 1 := by
  simp [falling,factor]

theorem falling_vanish (h : n i < q i) : falling m n q = 0 := by
  exact Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [factor,Nat.descFactorial_eq_zero_iff_lt.mpr h])

theorem falling_nonneg (m : ℕ) (n q : I → ℕ) : 0 ≤ falling m n q :=
  Finset.prod_nonneg fun _ _ => by unfold factor; positivity

theorem falling_le (hm : 0 < m) (hn : ∀ j, n j ≤ m) (q : I → ℕ) : falling m n q ≤ 1 := by
  refine Finset.prod_le_one₀ (fun _ _ => by unfold factor; positivity) fun j _ => ?_
  rw [factor,div_le_one (by positivity)]
  exact_mod_cast (Nat.descFactorial_le_pow (n j) (q j)).trans (Nat.pow_le_pow_left (hn j) _)

theorem falling_step [DecidableEq I] (m : ℕ) (n q : I → ℕ) (i : I) :
    falling m (n+single i) (q+single i) =
      ((n i:ℝ)+1)/(m:ℝ) * falling m n q := by
  have he (u v : I → ℕ) : falling m u v =
      factor m (u i) (v i) * ∏ j ∈ Finset.univ.erase i, factor m (u j) (v j) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
  rw [he,he,← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun j hj => ?_)
  · simp only [Pi.add_apply,single,Pi.single_eq_same,factor,Nat.succ_descFactorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ',div_mul_div_comm]
  simp only [single,Pi.add_apply,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1,add_zero]

variable {α : Type} {l : Filter α} {M N : α → ℕ} {x : ℝ}

theorem factor_limit (hm : Tendsto M l atTop)
    (hn : Tendsto (fun a => (N a:ℝ) / M a) l (𝓝 x)) (k : ℕ) :
    Tendsto (fun a => factor (M a) (N a) k) l (𝓝 (x^k)) := by
  induction k with
  | zero => simpa [factor] using (tendsto_const_nhds (x := (1:ℝ)) (f := l))
  | succ k ih =>
    have hk := (tendsto_const_nhds (x := (k:ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hm)
    have ht : Tendsto (fun a => ((N a-k:ℕ):ℝ) / M a) l (𝓝 x) := by
      have hu := hn.sub hk
      rw [sub_zero] at hu
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu hn (fun a => ?_) (fun a => ?_)
      · rw [Function.comp_apply,← sub_div]
        apply div_le_div_of_nonneg_right _ (by positivity)
        rcases le_total k (N a) with h|h
        · exact (Nat.cast_sub h).symm.le
        exact (sub_nonpos.mpr (Nat.cast_le.mpr h)).trans (by positivity)
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity)
    rw [pow_succ']
    simpa only [factor,Nat.descFactorial_succ,Nat.cast_mul,pow_succ',div_mul_div_comm] using
      ht.mul ih

theorem falling_limit {R : α → I → ℕ} {r : I → ℝ} (hm : Tendsto M l atTop)
    (hr : ∀ i, Tendsto (fun a => (R a i:ℝ) / M a) l (𝓝 (r i))) (q : I → ℕ) :
    Tendsto (fun a => falling (M a) (R a) q) l (𝓝 (∏ i, r i ^ q i)) :=
  tendsto_finsetProd _ fun i _ => factor_limit hm (hr i) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Clone
end
