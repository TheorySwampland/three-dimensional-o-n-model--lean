module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfSpace

/-! Translations of labelled polynomials on the reflected side.
Both the displacement and its reflected adjoint preserve the region.
The adjoint identity makes translation well defined on the null quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction

open QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (clusterTensor clusterTensor_apply
  translateTest translateTest_apply)
open scoped InnerProductSpace

variable {N : ℕ+} {P : Region} {R : Mirror} {M : MomentFamily N}

def TranslationInvariant (M : MomentFamily N) : Prop :=
  ∀ (n : ℕ) (l : Fin n → Fin N) (v : Point 2) (f g : Test 2 n),
    (∀ x, g x = f (fun j => x j + v)) → M n l g = M n l f

def BoundedProducts (M : MomentFamily N) : Prop :=
  ∀ (n m : ℕ) (l : Fin n → Fin N) (q : Fin m → Fin N) (f : Test 2 n) (g : Test 2 m),
    ∃ C : ℝ, ∀ v : Point 2, ‖M (n+m) (Fin.append l q) (clusterTensor f g v)‖ ≤ C

structure ReflectedSpace (M : MomentFamily N) (R : Mirror) (P : Region) : Prop where
  positive : PositiveForm M R P
  involutive : Function.Involutive R
  invariant : TranslationInvariant M
  bounded : BoundedProducts M

def Admissible (P : Region) (a : Point 2) : Prop :=
  ∀ (n : ℕ) (x : Config 2 n), x ∈ P n → (fun i => x i + a) ∈ P n

theorem Admissible.zero (P : Region) : Admissible P 0 := by
  intro n x hx
  simpa using hx

theorem Admissible.add {a b : Point 2} (ha : Admissible P a) (hb : Admissible P b) :
    Admissible P (a+b) := by
  intro n x hx
  simpa only [add_assoc] using hb n _ (ha n x hx)

def offsets (R : Mirror) (P : Region) : AddSubmonoid (Point 2) where
  carrier := {a | Admissible P a ∧ Admissible P (-R a)}
  zero_mem' := ⟨.zero P, by simpa using Admissible.zero P⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨ha.1.add hb.1, by simpa only [map_add,neg_add] using ha.2.add hb.2⟩

def HalfWord.shift (u : HalfWord N P) (a : Point 2) (ha : Admissible P a) : HalfWord N P where
  order := u.order
  labels := u.labels
  test := translateTest (-a) u.test
  support := by
    let τ : Config 2 u.order ≃ₜ Config 2 u.order := Homeomorph.addRight (fun _ => -a)
    have he : ⇑(translateTest (-a) u.test) = ⇑u.test ∘ τ := funext (translateTest_apply _ _)
    rw [he,tsupport_comp_eq_preimage]
    intro x hx
    have ht := ha _ _ (u.support (show τ x ∈ tsupport ⇑u.test from hx))
    change (fun i => (x i + -a) + a) ∈ _ at ht
    simpa using ht

theorem HalfWord.shift_zero (u : HalfWord N P) : u.shift 0 (.zero P) = u := by
  have he : translateTest (-0) u.test = u.test := by
    ext
    simp
  cases u
  simp only [shift] at *
  congr 1

theorem HalfWord.shift_shift (u : HalfWord N P) {a b : Point 2}
    (ha : Admissible P a) (hb : Admissible P b) :
    (u.shift b hb).shift a ha = u.shift (a+b) (ha.add hb) := by
  have he : translateTest (-a) (translateTest (-b) u.test) = translateTest (-(a+b)) u.test := by
    ext
    simp only [translateTest_apply,add_assoc,neg_add]
  unfold shift
  congr 1

theorem innerWord_shift (M : MomentFamily N) (R : Mirror) (u v : HalfWord N P)
    (a : Point 2) (ha : Admissible P a) :
    innerWord M R u (v.shift a ha) =
      M (u.order+v.order) (Fin.append u.labels v.labels)
        (clusterTensor (reflect R u.test) v.test a) := by
  have he : reflectedTensor R u.test (translateTest (-a) v.test) =
      clusterTensor (reflect R u.test) v.test a := by
    ext
    simp [reflectedTensor, sub_eq_add_neg]
  simp only [innerWord,HalfWord.shift,he]
  rfl

namespace ReflectedSpace

variable (h : ReflectedSpace M R P)

abbrev gram := h.positive.gram

def adjointOffset (a : offsets R P) : offsets R P :=
  ⟨-R a.val,a.property.2,by simpa only [map_neg,h.involutive a.val,neg_neg] using a.property.1⟩

theorem pair_shift (a : offsets R P) (u v : HalfWord N P) :
    h.gram.pair (u.shift a.val a.property.1) v =
      h.gram.pair u (v.shift (h.adjointOffset a).val (h.adjointOffset a).property.1) := by
  change M _ _ (reflectedTensor R (translateTest (-a.val) u.test) v.test) =
    M _ _ (reflectedTensor R u.test (translateTest (- -R a.val) v.test))
  apply h.invariant _ _ (-R a.val)
  intro x
  simp only [reflectedTensor_spec R _ _ _,translateTest_apply,map_add,map_neg,h.involutive a.val,
    neg_neg,neg_add_cancel_right]

def move (a : offsets R P) : Module.End ℂ h.gram.domain :=
  h.gram.action (fun u => u.shift a.val a.property.1)

theorem move_ket (a : offsets R P) (u : HalfWord N P) :
    h.move a (h.gram.ket u) = h.gram.ket (u.shift a.val a.property.1) :=
  h.gram.action_ket (h.pair_shift a) u

theorem move_adjoint (a : offsets R P) (x y : h.gram.domain) :
    ⟪h.move a x, y⟫_ℂ = ⟪x, h.move (h.adjointOffset a) y⟫_ℂ :=
  h.gram.action_adjoint (h.pair_shift a) x y

theorem move_zero : h.move 0 = 1 := by
  apply h.gram.end_ext
  intro u
  rw [h.move_ket]
  exact congrArg h.gram.ket u.shift_zero

theorem move_add (a b : offsets R P) : h.move (a+b) = h.move a * h.move b := by
  apply h.gram.end_ext
  intro u
  rw [mul_apply_eq_comp,h.move_ket,h.move_ket,h.move_ket]
  exact congrArg h.gram.ket (u.shift_shift a.property.1 b.property.1).symm

end ReflectedSpace
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
end
