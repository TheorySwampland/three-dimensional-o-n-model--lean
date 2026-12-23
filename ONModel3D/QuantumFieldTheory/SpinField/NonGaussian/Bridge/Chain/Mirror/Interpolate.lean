module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-! A polynomial of bounded degree is recovered at the origin from its values at finitely many large arguments. A pointwise limit known only for large arguments therefore holds at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror

open Filter Polynomial
open scoped Topology

/-- A real function given by a polynomial of bounded degree. -/
def Poly (n : ℕ) (F : ℝ → ℝ) := ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x, F x = p.eval x

variable {F G : ℝ → ℝ} {m n : ℕ}

theorem Poly.const (c : ℝ) : Poly 0 (fun _ => c) := ⟨C c,by simp,fun x => by simp⟩

theorem Poly.line (a b : ℝ) : Poly 1 (fun x => a + x*b) :=
  ⟨C a + X * C b,by compute_degree,fun x => by
    simp only [eval_add,eval_mul,eval_X,eval_C]⟩

theorem Poly.mono (h : Poly m F) (hn : m ≤ n) : Poly n F :=
  ⟨h.choose,h.choose_spec.1.trans hn,h.choose_spec.2⟩

theorem Poly.add (hf : Poly n F) (hg : Poly n G) : Poly n (fun x => F x + G x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨r,hr,k⟩ := hg
  exact ⟨p+r,(natDegree_add_le _ _).trans (max_le hp hr),fun x => by simp only [eval_add,h,k]⟩

theorem Poly.mul (hf : Poly m F) (hg : Poly n G) : Poly (m+n) (fun x => F x * G x) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨r,hr,k⟩ := hg
  exact ⟨p*r,natDegree_mul_le.trans (add_le_add hp hr),fun x => by simp only [eval_mul,h,k]⟩

theorem Poly.pow (hf : Poly m F) (k : ℕ) : Poly (k*m) (fun x => F x ^ k) := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p^k,natDegree_pow_le.trans (Nat.mul_le_mul_left k hp),fun x => by simp only [eval_pow,h]⟩

theorem Poly.sum {K : Type*} (S : Finset K) {H : K → ℝ → ℝ} (h : ∀ i ∈ S, Poly n (H i)) :
    Poly n (fun x => ∑ i ∈ S, H i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Poly.const 0).mono (Nat.zero_le n)
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem interpolate (n : ℕ) (B : ℝ) : ∃ s c : Fin (n+1) → ℝ, (∀ j, B < s j) ∧
    ∀ F, Poly n F → F 0 = ∑ j, c j * F (s j) := by
  let s : Fin (n+1) → ℝ := fun j => B+1+j
  have hs : Set.InjOn s (Finset.univ : Finset (Fin (n+1))) := fun i _ j _ h =>
    Fin.ext (Nat.cast_injective (add_left_cancel h : ((i:ℕ):ℝ) = ((j:ℕ):ℝ)))
  refine ⟨s,fun j => (Lagrange.basis Finset.univ s j).eval 0,fun j => ?_,?_⟩
  · have : (0:ℝ) ≤ ((j:ℕ):ℝ) := Nat.cast_nonneg _
    dsimp only [s]
    linarith only [this]
  rintro F ⟨p,hp,h⟩
  have hd : p.degree < ((Finset.univ : Finset (Fin (n+1))).card : ℕ) := by
    rw [Finset.card_univ,Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self n)
  rw [h,Lagrange.eq_interpolate hs hd,Lagrange.interpolate_apply,eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ => by simp only [eval_mul,eval_C,h,mul_comm]

/-- Limits at all large arguments determine the limit at the origin. -/
theorem limit_zero {ι : Type*} {f : Filter ι} {H : ι → ℝ → ℝ} {B : ℝ}
    (hH : ∀ i, Poly n (H i)) (hG : Poly n G)
    (h : ∀ x, B < x → Tendsto (fun i => H i x) f (𝓝 (G x))) :
    Tendsto (fun i => H i 0) f (𝓝 (G 0)) := by
  obtain ⟨s,c,hs,hc⟩ := interpolate n B
  rw [hc G hG]
  exact (tendsto_finsetSum _ fun j _ => (h _ (hs j)).const_mul (c j)).congr
    fun i => (hc _ (hH i)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Mirror
end
