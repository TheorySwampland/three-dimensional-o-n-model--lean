module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Insertion

/-! Finite tensor expansions and their complete mixed Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def tensorSpan (d n : ℕ) : Submodule ℂ (Test d n) :=
  Submodule.span ℂ {f | ∃ u : Fin n → Window d, f = SchwartzMap.productTensor u}

theorem tensorSpan_expansion {f : Test d n} (hf : f ∈ tensorSpan d n) :
    ∃ (r : ℕ) (a : Fin r → ℂ) (u : Fin r → Fin n → Window d),
      f = ∑ i, a i • SchwartzMap.productTensor (u i) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨1,fun _ => 1,fun _ => u,by simp⟩
  | zero => exact ⟨0,Fin.elim0,Fin.elim0,by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨r,a,u,rfl⟩ := hx
    obtain ⟨s,b,v,rfl⟩ := hy
    refine ⟨r+s,Fin.append a b,Fin.append u v,?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  | smul c _ _ hx =>
    obtain ⟨r,a,u,rfl⟩ := hx
    refine ⟨r,fun i => c * a i,u,?_⟩
    simp only [Finset.smul_sum,mul_smul]

def blockPair (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label)
    (f : Test d n) (g : Test d m) :=
  W (n+m) (Fin.append (l ∘ Fin.rev) b) (f.conjTensorProduct g)

theorem blockPair_products (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label)
    (u : Fin n → Window d) (v : Fin m → Window d) :
    blockPair W l b (SchwartzMap.productTensor u) (SchwartzMap.productTensor v) =
      pairing W (make l u) (make b v) := by
  rw [blockPair,pairing_make]
  exact congrArg _ (SchwartzMap.ext fun x => (adjointTensor u v x).symm)

theorem blockPair_expansion (W : JointDistribution d Label) (l : Fin n → Label) (b : Fin m → Label)
    {r s : ℕ} (a : Fin r → ℂ) (c : Fin s → ℂ) (u : Fin r → Fin n → Window d)
    (v : Fin s → Fin m → Window d) :
    blockPair W l b (∑ i, a i • SchwartzMap.productTensor (u i))
      (∑ j, c j • SchwartzMap.productTensor (v j)) =
      ∑ i, ∑ j, conj (a i) * c j * pairing W (make l (u i)) (make b (v j)) := by
  have h (f : Fin r → Test d n) (g : Fin s → Test d m) :
      (∑ i, f i).conjTensorProduct (∑ j, g j) = ∑ i, ∑ j, (f i).conjTensorProduct (g j) := by
    apply SchwartzMap.ext
    intro x
    simp only [sum_apply,SchwartzMap.conjTensorProduct_apply,map_sum,
      Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [← blockPair_products,blockPair,h,map_sum,SchwartzMap.conjTensorProduct_smul_left,
    SchwartzMap.conjTensorProduct_smul_right,map_smul,smul_eq_mul,mul_assoc,mul_left_comm]

theorem WordPositive.on_span (hp : WordPositive W) (k : ℕ) (n : Fin k → ℕ)
    (l : (i : Fin k) → Fin (n i) → Label) (f : (i : Fin k) → Test d (n i))
    (hf : ∀ i, f i ∈ tensorSpan d (n i)) :
    let q := ∑ i, ∑ j, blockPair W (l i) (l j) (f i) (f j)
    q.im = 0 ∧ 0 ≤ q.re := by
  choose r a u hu using fun i => tensorSpan_expansion (hf i)
  let I := Σ i : Fin k, Fin (r i)
  let w (p : I) := make (l p.1) (u p.1 p.2)
  let c (p : I) := a p.1 p.2
  have hsum : (∑ i, ∑ j, blockPair W (l i) (l j) (f i) (f j)) =
      ∑ p : Σ i : Fin k, Fin (r i), ∑ q : Σ j : Fin k, Fin (r j), conj (c p) * c q * pairing W (w p) (w q) := by
    simp only [hu,blockPair_expansion,Fintype.sum_sigma,w,c]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  dsimp only
  rw [hsum]
  exact hp.finite w c

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
