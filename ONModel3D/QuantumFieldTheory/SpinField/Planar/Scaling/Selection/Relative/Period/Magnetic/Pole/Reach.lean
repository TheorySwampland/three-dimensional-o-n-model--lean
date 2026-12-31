module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Defect

/-! The constant component of the projected impulse response reaches every physical coordinate. The proof uses only the exact renewal identity and the weak defect estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open scoped Classical

variable {ι τ J : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [Fintype τ]
    [DecidableEq ι] [DecidableEq τ] {K D : ℕ → Matrix ι ι J}
    {U : Matrix ι τ J} {A T : Matrix τ τ J} {P : Matrix τ ι J}
    {ρ : J →ₐ[ℝ] ℝ} {p : ℕ} {Y : Matrix τ ι ℝ}

omit [DecidableEq ι] [DecidableEq τ] [Fintype τ] in
theorem projected_restart (D : ℕ → Matrix ι ι J) (ρ : J →ₐ[ℝ] ℝ) (P : Matrix τ ι J)
    (Y : Matrix τ ι ℝ) (u : ℕ → ι → J) (n : ℕ) (i : τ) :
    ∑ k, convolve (fun j => ρ (u j k)) (fun j => ρ ((P*D j) i k) - Y i k) (n+1) =
      ρ ((P *ᵥ restart D u n) i) - ∑ k, Y i k * ∑ j ∈ Finset.range (n+1), ρ (u j k) := by
  simp only [convolve,Nat.add_sub_cancel,mul_sub,sum_sub_distrib,mul_sum,restart,
    Matrix.mulVec_sum,Matrix.mulVec_mulVec,Finset.sum_apply,map_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.mulVec,dotProduct,map_sum]
    exact sum_congr rfl fun k _ => by rw [map_mul,mul_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_comm _ _

variable [FiniteDimensional ℝ J]

theorem Impulse.reaches (h : Impulse K D) (g : Regular ρ p P K U A T)
    (hy : ∀ i k, Modes p {1}ᶜ (fun j => ρ ((P*D j) i k) - Y i k)) :
    Function.Surjective Y.mulVec := by
  intro v
  let w := fun j => algebraMap ℝ J (v j)
  let x := forward T U w
  let u := x - history K x
  have hs (k) : Summable (fun j => ρ (u j k)) := g.summable w k ρ.toLinearMap
  refine ⟨fun k => ∑' j, ρ (u j k),?_⟩
  funext i
  have hm : Modes p {1}ᶜ (fun n => ∑ k, convolve
      (fun j => ρ (u j k)) (fun j => ρ ((P*D j) i k) - Y i k) n) :=
    modes_sum univ _ (fun k _ => (hy i k).convolve (hs k))
  apply Eq.symm
  apply sub_eq_zero.mp
  apply hm.limit_zero
  have ht := tendsto_finsetSum univ fun k _ => ((hs k).hasSum.tendsto_sum_nat).const_mul (Y i k)
  refine (tendsto_const_nhds (x := v i) |>.sub ht).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [projected_restart,show restart D u = x from h.restart_defect x]
  have he : ρ ((P *ᵥ x n) i) = v i := (congrFun (g.constant w n) i).trans (ρ.commutes _)
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
