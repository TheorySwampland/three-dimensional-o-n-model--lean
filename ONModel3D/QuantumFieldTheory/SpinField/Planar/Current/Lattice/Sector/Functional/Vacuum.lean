module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Spell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slice.Edge.Leg.Inner.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-!
# Vacuum means of spin words

The kernels of the scaling limit are symmetric, so they define one function
on words. Its symmetries are those of the kernels.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Critical NonGaussian Scaling MeasureTheory QFTInfra.Foundation QFTInfra.CFT Filter
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Bound (Base)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {n : ℕ}

/-- Two listings of one multiset differ by a permutation. -/
theorem exists_perm {α : Type} {f g : Fin n → α}
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Equiv.Perm (Fin n), f = g ∘ e := by
  classical
  have hc (a : α) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have hh := congrArg (Multiset.count a) h
    rw [Multiset.count_map, Multiset.count_map] at hh
    rw [Fintype.card_subtype, Fintype.card_subtype]
    simpa only [Finset.card_def, Finset.filter_val, eq_comm] using hh
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (hc a)).trans (Equiv.sigmaFiberEquiv g))
  exact ⟨e, funext fun i => ((Fintype.equivOfCardEq (hc (f i))) ⟨i, rfl⟩).property.symm⟩

/-- The kernel of a word, zero on words with a bond. -/
def mean (K : Kernel 2) (w : Word) : ℝ :=
  open Classical in
  if h : ∃ a : (n : ℕ) × (Fin n → Fin 2) × Config 2 n, w = word (.inl ∘ a.2.1) a.2.2 then
    K h.choose.1 h.choose.2.1 h.choose.2.2 else 0

/-- Reordering the insertions does not change a kernel. -/
def Symmetric (K : Kernel 2) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin 2) (y : Config 2 n) (e : Equiv.Perm (Fin n)),
    Function.Injective y → K n (l ∘ e) (y ∘ e) = K n l y

theorem symmetric (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) : Symmetric K :=
  fun _ l y e hy =>
    (Stress.Fixed.Construction.ContactGrid.Slice.Leg.Inner.kernel_perm hν hS h l y e (hy.comp e.injective)).symm

theorem mean_word (hK : Symmetric K) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) : mean K (word (.inl ∘ l) y) = K n l y := by
  have hex : ∃ a : (n : ℕ) × (Fin n → Fin 2) × Config 2 n,
      word (.inl ∘ l) y = word (.inl ∘ a.2.1) a.2.2 := ⟨⟨n, l, y⟩, rfl⟩
  unfold mean
  rw [dite_eq_left hex]
  have hs := hex.choose_spec
  generalize hex.choose = a at hs ⊢
  obtain ⟨m, l', y'⟩ := a
  have hc : n = m := by simpa [word] using congrArg Multiset.card hs
  subst hc
  obtain ⟨e, he⟩ := exists_perm hs
  have hl : l = l' ∘ e := funext fun i => Sum.inl.inj (congrArg Prod.fst (congrFun he i))
  have hp : y = y' ∘ e := funext fun i => congrArg Prod.snd (congrFun he i)
  have hy' : Function.Injective y' := by
    rw [hp] at hy
    exact hy.of_comp_right e.surjective
  rw [hl, hp]
  exact (hK n l' y' e hy').symm

theorem shift_word (l : Fin n → Base) (y : Config 2 n) (x : Point 2) :
    shift x (word l y) = word l fun i => y i + x := Multiset.map_map _ _ _

theorem flip_word (l : Fin n → Base) (y : Config 2 n) :
    flip (word l y) = word l fun i => mirror (y i) := Multiset.map_map _ _ _

theorem color_word (l : Fin n → Fin 2) (y : Config 2 n) (j : Fin 2) :
    color j (word (.inl ∘ l) y) = (Finset.univ.filter fun i => l i = j).card := by
  unfold color word
  rw [Multiset.countP_map, Finset.card_def, Finset.filter_val]
  simp

theorem kernel_translate (h : Conformal K Δ) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) (x : Point 2) : K n l (fun i => y i + x) = K n l y := by
  have hh := (h n l y hy).1 1 x 1 (by simp) one_pos
  simpa only [one_smul, Matrix.one_mulVec, Real.one_rpow, one_mul] using hh

theorem kernel_mirror (h : Conformal K Δ) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y) : K n l (fun i => mirror (y i)) = K n l y := by
  let v : Fin 3 → ℝ := Function.update 1 0 (-1)
  have hv (i : Fin 3) : v i * v i = 1 := by
    by_cases hi : i = 0 <;> simp [v, hi]
  have hQ : (Matrix.diagonal v).transpose * Matrix.diagonal v = 1 := by
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hv)
  have hm (p : Point 2) : (Matrix.diagonal v).mulVec p = mirror p := by
    funext i
    rw [Matrix.mulVec_diagonal]
    by_cases hi : i = 0
    · subst i
      simp [v]
    · rw [mirror_ne_coord _ hi]
      simp [v, hi]
  have hh := (h n l y hy).1 (Matrix.diagonal v) 0 1 hQ one_pos
  simpa only [one_smul, hm, add_zero, Real.one_rpow, one_mul] using hh

theorem kernel_color (h : IsConformalScalingLimit ν S z μ M W K Δ) (l : Fin n → Fin 2)
    {y : Config 2 n} (hy : Function.Injective y) (j : Fin 2)
    (hj : Odd (Finset.univ.filter fun i => l i = j).card) : K n l y = 0 := by
  have hh := Stress.Color.kernel h.internal h.reconstruction.1 h.separated (Equiv.refl _)
    (fun i => !decide (i = j)) l y hy
  have hc (a : Fin 2) : Stress.Color.coeff (fun i => !decide (i = j)) a =
      if a = j then -1 else 1 := by
    by_cases ha : a = j <;> simp [Stress.Color.coeff, Stress.direction, ha]
  have hp : (∏ i, Stress.Color.coeff (fun i => !decide (i = j)) (l i)) = -1 := by
    simp only [hc]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, hj.neg_one_pow]
  rw [hp, neg_one_mul] at hh
  exact neg_eq_self.mp hh.symm

theorem mean_pair (hK : Symmetric K) (hn : UnitTwoPoint K Δ) (i : Fin 2) {p r : Point 2}
    (hp : p ≠ r) : mean K (spinAt i p + spinAt i r) ≠ 0 := by
  have hi : Function.Injective ![p, r] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  have hk : mean K (spinAt i p + spinAt i r) = radius (p - r) ^ (-2 * Δ) := by
    rw [← word_pair]
    exact (mean_word hK ![i, i] hi).trans ((hn i i p r hp).trans (ite_eq_left rfl))
  rw [hk]
  exact (Real.rpow_pos_of_pos (Stress.Geometry.radius_pos (sub_ne_zero.mpr hp)) _).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
