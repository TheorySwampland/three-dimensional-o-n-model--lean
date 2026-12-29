module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror.Word

/-!
# Permutations and polarizations of the joint kernel

A linear relation between observables at one site holds in every lattice
word, and therefore in the limit at distinct points. This gives the
linearity in each polarization and the two algebraic identities of the
stress tensor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror

open Critical NonGaussian Filter MeasureTheory Function
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Scaling.Collision (cell)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : LocalTensor}
  {z : Spacing → Spacing} {G : Mixed} {n : ℕ}

theorem permutation {I : Type*} {F : LatticeObservable I} {G : SeparatedKernel 2 I ℝ}
    (hG : HasLatticeCorrelations ν F G) (l : Fin n → I) {x : Config 2 n} (hx : Injective x)
    (π : Equiv.Perm (Fin n)) : G n (l ∘ π) (x ∘ π) = G n l x := by
  refine tendsto_nhds_unique (word_tendsto hG (l ∘ π) (hx.comp π.injective))
    ((word_tendsto hG l hx).congr fun a => integral_congr_ae (.of_forall fun σ => ?_))
  exact (Equiv.prod_comp π fun i => F a (l i) (cell a (x i)) σ).symm

private theorem word_update (a : Spacing) (l : Fin n → Label) (p : Fin n → Site) (i : Fin n)
    (m : Label) (σ : SpinConfiguration 2) :
    ∏ j, observable z U a (update l i m j) (p j) σ = observable z U a m (p i) σ *
      ∏ j ∈ Finset.univ.erase i, observable z U a (l j) (p j) σ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self]
  refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

/-- A finite linear relation between observables passes to one slot of the kernel. -/
theorem slot_combination (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) {S : Type*} [Fintype S] (c : S → ℝ) (m : Label)
    (k : S → Label) (he : ∀ a p σ, observable z U a m p σ =
      ∑ s, c s * observable z U a (k s) p σ) :
    G n (update l i m) x = ∑ s, c s * G n (update l i (k s)) x := by
  refine tendsto_nhds_unique (word_tendsto hG (update l i m) hx)
    ((tendsto_finsetSum _ fun s _ =>
      (word_tendsto hG (update l i (k s)) hx).const_mul (c s)).congr fun a => ?_)
  simp only [latticeCorrelation, ← integral_const_mul]
  rw [← integral_finsetSum _ fun s _ => (word_integrable hU z a _ _).const_mul (c s)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  simp only [word_update, he, Finset.sum_mul, mul_assoc]

/-- Linearity of an observable in its polarization gives linearity of the kernel. -/
theorem slot_linear (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) {V : Type*} [AddCommGroup V] [Module ℝ V] (k : V → Label)
    (ha : ∀ a p σ v w, observable z U a (k (v + w)) p σ =
      observable z U a (k v) p σ + observable z U a (k w) p σ)
    (hs : ∀ a p σ (c : ℝ) v, observable z U a (k (c • v)) p σ =
      c * observable z U a (k v) p σ) :
    IsLinearMap ℝ fun v : V => G n (update l i (k v)) x where
  map_add v w := by
    have h := slot_combination hU hG l hx i ![1, 1] (k (v + w)) ![k v, k w]
      fun a p σ => by simp [Fin.sum_univ_two, ha]
    simpa [Fin.sum_univ_two] using h
  map_smul c v := by
    have h := slot_combination hU hG l hx i (fun _ : Unit => c) (k (c • v)) (fun _ => k v)
      fun a p σ => by simp [hs]
    simpa using h

theorem spin_linear (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) :
    IsLinearMap ℝ fun v : Current.SpinVector => G n (update l i (.inl (.inl v))) x := by
  refine slot_linear hU hG l hx i (fun v => .inl (.inl v)) (fun a p σ v w => ?_)
    fun a p σ c v => ?_
  · change (z a).val * (∑ i, (v i + w i) * (σ p).val i) =
      (z a).val * (∑ i, v i * (σ p).val i) + (z a).val * ∑ i, w i * (σ p).val i
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  · change (z a).val * (∑ i, (c * v i) * (σ p).val i) =
      c * ((z a).val * ∑ i, v i * (σ p).val i)
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

theorem current_linear (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) :
    IsLinearMap ℝ fun v : Point 2 => G n (update l i (axial v)) x := by
  refine slot_linear hU hG l hx i axial (fun a p σ v w => ?_) fun a p σ c v => ?_
  · change a.val⁻¹ ^ 2 * (∑ i, (v i + w i) * Current.bond betaChi i p σ) =
      a.val⁻¹ ^ 2 * (∑ i, v i * Current.bond betaChi i p σ) +
        a.val⁻¹ ^ 2 * ∑ i, w i * Current.bond betaChi i p σ
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  · change a.val⁻¹ ^ 2 * (∑ i, (c * v i) * Current.bond betaChi i p σ) =
      c * (a.val⁻¹ ^ 2 * ∑ i, v i * Current.bond betaChi i p σ)
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

theorem tensor_linear (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) :
    IsLinearMap ℝ fun A : Frame 2 => G n (update l i (.inr A)) x := by
  refine slot_linear hU hG l hx i (fun A => .inr A) (fun a p σ A B => ?_) fun a p σ c A => ?_
  · change a.val⁻¹ ^ 3 * (∑ i, ∑ j, (A i j + B i j) * U (fun x => σ (p + x)) i j) =
      a.val⁻¹ ^ 3 * (∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j) +
        a.val⁻¹ ^ 3 * ∑ i, ∑ j, B i j * U (fun x => σ (p + x)) i j
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  · change a.val⁻¹ ^ 3 * (∑ i, ∑ j, (c * A i j) * U (fun x => σ (p + x)) i j) =
      c * (a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j)
    simp only [mul_assoc, ← Finset.mul_sum]
    ring

theorem tensor_transpose (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) (A : Frame 2) :
    G n (update l i (.inr A.transpose)) x = G n (update l i (.inr A)) x := by
  have h := slot_combination hU hG l hx i (fun _ : Unit => 1) (.inr A.transpose)
    (fun _ => .inr A) fun a p σ => by
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul, one_mul]
      change a.val⁻¹ ^ 3 * (∑ i, ∑ j, A j i * U (fun x => σ (p + x)) i j) =
        a.val⁻¹ ^ 3 * ∑ i, ∑ j, A i j * U (fun x => σ (p + x)) i j
      rw [Finset.sum_comm]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [(hU.symmetric _).apply]
  simpa using h

theorem tensor_one (hU : IsLocalTensor ν U)
    (hG : HasLatticeCorrelations ν (observable z U) G) (l : Fin n → Label) {x : Config 2 n}
    (hx : Injective x) (i : Fin n) : G n (update l i (.inr 1)) x = 0 := by
  have h := slot_combination hU hG l hx i (fun s : Empty => s.elim) (.inr 1)
    (fun s : Empty => s.elim) fun a p σ => by
      change a.val⁻¹ ^ 3 * (∑ i, ∑ j, (1 : Frame 2) i j * U (fun x => σ (p + x)) i j) = _
      have ht := hU.traceless fun x => σ (p + x)
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, Finset.univ_eq_empty, Finset.sum_empty]
      exact mul_eq_zero_of_right _ ht
  simpa using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Joint.Mirror
end
