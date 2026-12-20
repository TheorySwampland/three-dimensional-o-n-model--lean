module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Field

/-! Exchange the two adjacent insertions after an arbitrary prefix.
The same transposition acts on the component list and on the test
coordinates in the Wightman locality axiom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom

variable {d n m : ℕ} {Label : Type*} {W : JointDistribution d Label}

def Locality (W : JointDistribution d Label) : Prop :=
  ∀ (k : ℕ) (l : Fin k → Label) (i : Fin k) (hi : i.val + 1 < k) (f g : Test d k),
    let j : Fin k := ⟨i.val + 1, hi⟩
    (∀ x, f x ≠ 0 → Spacelike (x i - x j)) →
    (∀ x, g x = f (x ∘ Equiv.swap i j)) → W k l f = W k (l ∘ Equiv.swap i j) g

def first (n m : ℕ) : Fin (n + (m+2)) := Fin.natAdd n 0

def second (n m : ℕ) : Fin (n + (m+2)) := Fin.natAdd n (Fin.succ (0 : Fin (m+1)))

def middle {X : Type*} (u : Fin n → X) (a b : X) (v : Fin m → X) : Fin (n+(m+2)) → X :=
  Fin.append u (Fin.cons a (Fin.cons b v))

theorem middle_first {X : Type*} (u : Fin n → X) (a b : X) (v : Fin m → X) :
    middle u a b v (first n m) = a := by
  rw [middle,first,Fin.append_right,Fin.cons_zero]

theorem middle_second {X : Type*} (u : Fin n → X) (a b : X) (v : Fin m → X) :
    middle u a b v (second n m) = b := by
  rw [middle,second,Fin.append_right,Fin.cons_succ,Fin.cons_zero]

theorem middle_swap {X : Type*} (u : Fin n → X) (a b : X) (v : Fin m → X) :
    middle u a b v ∘ Equiv.swap (first n m) (second n m) = middle u b a v := by
  funext i
  rw [Function.comp_apply]
  have fix (k : Fin (n+(m+2))) (hk : k ≠ first n m) (hk' : k ≠ second n m) :
      Equiv.swap (first n m) (second n m) k = k := Equiv.swap_apply_of_ne_of_ne hk hk'
  induction i using Fin.addCases with
  | left i =>
    have h1 : i.castAdd (m+2) ≠ first n m := by
      intro h
      have hv := congrArg Fin.val h
      simp [first] at hv
      omega
    have h2 : i.castAdd (m+2) ≠ second n m := by
      intro h
      have hv := congrArg Fin.val h
      simp [second] at hv
      omega
    rw [fix _ h1 h2,middle,middle,Fin.append_left,Fin.append_left]
  | right i =>
    induction i using Fin.cases with
    | zero =>
      change middle u a b v (Equiv.swap _ _ (first n m)) = _
      rw [Equiv.swap_apply_left,middle_second]
      exact (middle_first u b a v).symm
    | succ i =>
      induction i using Fin.cases with
      | zero =>
        change middle u a b v (Equiv.swap _ _ (second n m)) = _
        rw [Equiv.swap_apply_right,middle_first]
        exact (middle_second u b a v).symm
      | succ i =>
        have h1 : Fin.natAdd n i.succ.succ ≠ first n m :=
          (Fin.natAdd_injective _ n).ne (Fin.succ_ne_zero _)
        have h2 : Fin.natAdd n i.succ.succ ≠ second n m :=
          (Fin.natAdd_injective _ n).ne (Fin.succ_injective _ |>.ne (Fin.succ_ne_zero _))
        rw [fix _ h1 h2,middle,middle,Fin.append_right,Fin.append_right]
        simp only [Fin.cons_succ]

theorem moment_middle (W : JointDistribution d Label) (u v : Word d Label)
    (a b : Label) (f g : Window d) :
    moment W (u ++ (a,f) :: (b,g) :: v) =
      W _ (middle (labels u) a b (labels v))
        (SchwartzMap.productTensor (middle (tests u) f g (tests v))) := by
  rw [middle,middle,← moment_make,← make_append,make_prepend,make_prepend,
    make_labels_tests,make_labels_tests]

theorem Locality.exchange (hl : Locality W) (a b : Label) (f g : Window d)
    (hsep : ∀ x ∈ tsupport ⇑f, ∀ y ∈ tsupport ⇑g, Spacelike (x-y)) (u v : Word d Label) :
    moment W (u ++ (a,f) :: (b,g) :: v) = moment W (u ++ (b,g) :: (a,f) :: v) := by
  rw [moment_middle,moment_middle,← middle_swap (labels u) a b (labels v)]
  have hi : (first u.length v.length).val + 1 < u.length+(v.length+2) :=
    (second u.length v.length).isLt
  refine hl _ _ (first u.length v.length) hi _ _ ?_ ?_
  · intro x hx
    rw [SchwartzMap.productTensor_apply] at hx
    have hn := Finset.prod_ne_zero_iff.mp hx
    have h1 := hn (first u.length v.length) (Finset.mem_univ _)
    have h2 := hn (second u.length v.length) (Finset.mem_univ _)
    rw [middle_first] at h1
    rw [middle_second] at h2
    exact hsep _ (subset_tsupport _ h1) _ (subset_tsupport _ h2)
  · intro x
    rw [SchwartzMap.productTensor_apply,SchwartzMap.productTensor_apply,← middle_swap _ f g _]
    refine Fintype.prod_equiv (Equiv.swap (first u.length v.length) (second u.length v.length))
      _ _ fun i => ?_
    have hj : (⟨_,hi⟩ : Fin (u.length+(v.length+2))) = second u.length v.length := rfl
    simp only [Function.comp_apply,hj,Equiv.swap_apply_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
