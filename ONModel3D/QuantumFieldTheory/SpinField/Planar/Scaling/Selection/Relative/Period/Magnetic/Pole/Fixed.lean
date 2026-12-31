module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Growth

/-! The implicit period equation with inverse powers determines the forward recurrence up to a vanishing tail. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Module Matrix
open scoped Classical

variable {ι σ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype ι] [Fintype τ] [DecidableEq τ]
    {K : ℕ → Matrix σ ι J} {X : Matrix ι τ J} {A T : Matrix τ τ J}
    {Y : Matrix σ τ J}

def Resolves (K : ℕ → Matrix σ ι J) (X : Matrix ι τ J) (A : Matrix τ τ J)
    (Y : Matrix σ τ J) : Prop :=
  ∀ i j (μ : Dual ℝ J), HasSum (fun n => μ ((K n * X * A^(n+1)) i j)) (μ (Y i j))

theorem Resolves.vector (h : Resolves K X A Y) (v : τ → J) (i : σ) (μ : Dual ℝ J) :
    HasSum (fun n => μ ((K n *ᵥ X *ᵥ A^(n+1) *ᵥ v) i)) (μ ((Y *ᵥ v) i)) := by
  simp only [Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec,dotProduct,map_sum]
  exact hasSum_sum (s := univ) fun j _ => by
    have hh := h i j (μ.comp (LinearMap.mulRight ℝ (v j)))
    simp only [Matrix.mul_assoc] at hh
    exact hh

omit [Fintype ι] [Algebra ℝ J] in
theorem cancel (ht : A*T = 1) (n : ℕ) : A^n*T^n = 1 := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mul]
  | succ n ih =>
    rw [pow_succ A,pow_succ' T,Matrix.mul_assoc,← Matrix.mul_assoc A,ht,Matrix.one_mul,ih]

def forward (T : Matrix τ τ J) (X : Matrix ι τ J) (v : τ → J) (n : ℕ) := X *ᵥ T^n *ᵥ v

theorem Resolves.tail (h : Resolves K X A Y) (ht : A*T = 1)
    (v : τ → J) (i : σ) (μ : Dual ℝ J) (n : ℕ) :
    HasSum (fun k => μ ((K (k+n) *ᵥ X *ᵥ A^(k+1) *ᵥ v) i))
      (μ (forward T Y v n i) - μ (history K (forward T X v) n i)) := by
  have hs := (hasSum_nat_add_iff' n).mpr (h.vector (T^n *ᵥ v) i μ)
  have he (k : ℕ) : A^(k+n+1) * T^n = A^(k+1) := by
    rw [show k+n+1 = k+1+n by omega,pow_add,Matrix.mul_assoc,cancel ht,Matrix.mul_one]
  have hg (k : ℕ) (hk : k ∈ Finset.range n) : A^(k+1) * T^n = T^(n-1-k) := by
    have := mem_range.mp hk
    have hf : T^n = T^(k+1) * T^(n-1-k) := by
      rw [← pow_add,show k+1+(n-1-k) = n by omega]
    rw [hf,← Matrix.mul_assoc,cancel ht,Matrix.one_mul]
  have hy : μ (history K (forward T X v) n i) =
      ∑ k ∈ Finset.range n, μ ((K k *ᵥ X *ᵥ A^(k+1) *ᵥ T^n *ᵥ v) i) := by
    rw [history,Finset.sum_apply,map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Matrix.mulVec_mulVec v,hg k hk]
    rfl
  rw [hy]
  refine hs.congr_fun fun k => ?_
  conv_rhs => rw [Matrix.mulVec_mulVec v,he k]

variable [FiniteDimensional ℝ J] {ρ : J →ₐ[ℝ] ℝ} {M : ℕ}

theorem Resolves.solves (h : Resolves K X A Y) (hK : Decays K)
    (hρ : (RingHom.ker ρ.toRingHom)^M = ⊥) (hA : A.map ρ = 1)
    (ht : A*T = 1) (v : τ → J) : Solves K (forward T X v) (forward T Y v) := by
  intro i μ
  apply Near.symm
  have hu := hK.tail (x := fun k => X *ᵥ A^(k+1) *ᵥ v)
    (grows_mat (x := fun k => A^(k+1) *ᵥ v) (grows_power hρ hA v) X) μ i
  exact hu.limit.congr fun n => (h.tail ht v i μ n).tsum_eq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
