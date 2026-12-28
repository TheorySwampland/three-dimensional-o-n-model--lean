module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Split

/-!
# Uniqueness and internal symmetries of the separated kernel

A signed permutation of the two magnetic labels preserves the spin pair
in a split insertion. Thus identities on the magnetic sector propagate to
all mixed orders, including nonsymmetric polarizations by linearity.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT
open Filter MeasureTheory
open scoped Topology

namespace Splitting

/-- A magnetic index is permuted, while a tensor label is left unchanged. -/
def relabel (e : Equiv.Perm (Fin 2)) : Fin 2 ⊕ Tensor → Fin 2 ⊕ Tensor := Sum.map e id

def sign (s : Fin 2 → ℝ) : Fin 2 ⊕ Tensor → ℝ := Sum.elim s (fun _ => 1)

def character {n : ℕ} (s : Fin 2 → ℝ) (l : Fin n → Fin 2 ⊕ Tensor) : ℝ :=
  ∏ i, sign s (l i)

variable {n : ℕ} {l : Fin n → Fin 2 ⊕ Tensor} {G H : ScalarStressKernel 2 (Fin 2)}
    {e : Equiv.Perm (Fin 2)} {s : Fin 2 → ℝ}

theorem character_permute (s : Fin 2 → ℝ) (l : Fin n → Fin 2 ⊕ Tensor)
    (π : Equiv.Perm (Fin n)) : character s (l ∘ π) = character s l :=
  Equiv.prod_comp π (fun i => sign s (l i))

theorem character_tensor (s : Fin 2 → ℝ) (l : Fin n → Fin 2 ⊕ Tensor) (A : Tensor) :
    character s (Fin.cons (.inr A) l) = character s l := by
  simp [character, Fin.prod_univ_succ, sign]

theorem character_pair (hs : ∀ i, s i ^ 2 = 1) (l : Fin n → Fin 2 ⊕ Tensor) (i : Fin 2) :
    character s (Fin.cons (.inl i) (Fin.cons (.inl i) l)) = character s l := by
  simp [character, Fin.prod_univ_succ, sign, ← mul_assoc, ← pow_two, hs]

/-- An identity between two mixed correlators for fixed labels, tested at
all mutually distinct configurations. -/
def Transports (G H : ScalarStressKernel 2 (Fin 2)) (e : Equiv.Perm (Fin 2))
    (s : Fin 2 → ℝ) {m : ℕ} (l : Fin m → Fin 2 ⊕ Tensor) : Prop :=
  ∀ x : Config 2 m, Function.Injective x →
    G m l x = character s l * H m (relabel e ∘ l) x

theorem split_transport (hs : ∀ i, s i ^ 2 = 1)
    (hpair : ∀ i : Fin 2, Transports G H e s (Fin.cons (.inl i) (Fin.cons (.inl i) l)))
    (Δ B h : ℝ) (A : Tensor) (x : Point 2) (y : Config 2 n)
    (hx : ∀ k : Fin 3, ∀ b : Bool, Function.Injective
      (Fin.cons (x + h • faceDirection k b) (Fin.cons (x - h • faceDirection k b) y))) :
    splitStress G Δ B h A x l y = character s l * splitStress H Δ B h A x (relabel e ∘ l) y := by
  rw [splitStress, splitStress, mul_left_comm (character s l)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp only
  rw [mul_left_comm (character s l)]
  congr 1
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [hpair i _ (hx k b), character_pair hs, Fin.comp_cons, Fin.comp_cons]
  rfl

/-- Transport from the pure magnetization sector to every number of
stress insertions. Only permutation symmetry, the linear tensor symmetries,
and point splitting are used. -/
theorem transport {Δ B : ℝ} (hg : G.IsConformal (fun _ => Δ))
    (hg' : HasPointSplitting G Δ B) (hh : H.IsConformal (fun _ => Δ))
    (hh' : HasPointSplitting H Δ B) (e : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ)
    (hs : ∀ i, s i ^ 2 = 1)
    (hspin : ∀ m (u : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ u) x = (∏ j, s (u j)) * H m (.inl ∘ e ∘ u) x) :
    ∀ m (l : Fin m → Fin 2 ⊕ Tensor), Transports G H e s l := by
  apply Splitting.induction (fun _ l => Transports G H e s l)
  · intro m u
    exact hspin m u
  · intro m l π ih x hx
    rw [← hg.permutation m l x hx π, ← hh.permutation m (relabel e ∘ l) x hx π,
      ← character_permute s l π]
    exact ih _ (hx.comp π.injective)
  · intro m l A ih y hy
    rw [← Fin.cons_self_tail y] at hy ⊢
    rw [character_tensor, Fin.comp_cons]
    change _ = character s l *
      H (m + 1) (Fin.cons (.inr A) (relabel e ∘ l)) (Fin.cons (y 0) (Fin.tail y))
    refine tendsto_nhds_unique (tendsto_head hg.stress hg' hy l A) ?_
    refine ((tendsto_head hh.stress hh' hy (relabel e ∘ l) A).const_mul _).congr' ?_
    filter_upwards [eventually_injective hy] with h hi
    exact (split_transport hs ih Δ B h _ _ _ hi).symm

end Splitting

variable {G H : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ}

/-- The separated mixed kernel is fixed by its pure magnetic sector
and the constants in the point-splitting prescription. -/
theorem HasPointSplitting.unique (hg : HasPointSplitting G Δ B) (hh : HasPointSplitting H Δ B)
    (hG : G.IsConformal (fun _ => Δ)) (hH : H.IsConformal (fun _ => Δ))
    (hmag : ∀ m (u : Fin m → Fin 2) (x : Config 2 m), Function.Injective x →
      G m (.inl ∘ u) x = H m (.inl ∘ u) x)
    (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (hx : Function.Injective x) :
    G n l x = H n l x := by
  have h := Splitting.transport hG hg hH hh (Equiv.refl _) (fun _ => 1)
    (fun _ => one_pow _) (fun m u y hy => by simpa using hmag m u y hy) n l x hx
  have hr : Splitting.relabel (Equiv.refl _) = id := by
    funext a
    cases a <;> rfl
  have hs : Splitting.sign (fun _ => 1) = fun _ => 1 := by
    funext a
    cases a <;> rfl
  simpa only [Splitting.character, hs, Finset.prod_const_one, one_mul, hr, Function.id_comp] using h

/-- Two constructions with the same fourth-moment normalization agree
at every separated mixed configuration. -/
theorem IsConformalStressTensor.kernel_unique {μ μ' : FieldLaw 2} {K : Kernel 2}
    {B' : ℝ} {T T' : Insertion}
    (h : IsConformalStressTensor μ K Δ B G T) (h' : IsConformalStressTensor μ' K Δ B' H T')
    (n : ℕ) (l : Fin n → Fin 2 ⊕ Tensor) (x : Config 2 n) (hx : Function.Injective x) :
    G n l x = H n l x := by
  have hb := tendsto_nhds_unique h.shear h'.shear
  subst B'
  exact h.splitting.unique h'.splitting h.conformal h'.conformal
    (fun m u y hy => (h.magnetization m u y hy).trans (h'.magnetization m u y hy).symm)
    n l x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
