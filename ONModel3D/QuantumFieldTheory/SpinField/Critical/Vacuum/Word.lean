module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition.Wightman
public import OSReconstruction.Wightman.SchwartzTensorProduct

/-! Products of complex test functions with ordered internal labels.
The list reversal in the vacuum form reverses both positions and
labels and conjugates each test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

abbrev Window (d : ℕ) := SchwartzMap (Point d) ℂ

abbrev Word (d : ℕ) (Label : Type*) := List (JointField.Letter d Label)

variable {d n m : ℕ} {Label : Type*}

def labels (u : Word d Label) (i : Fin u.length) : Label := (u.get i).1

def tests (u : Word d Label) (i : Fin u.length) : Window d := (u.get i).2

def make (l : Fin n → Label) (f : Fin n → Window d) : Word d Label :=
  List.ofFn fun i => (l i, f i)

theorem make_labels_tests (u : Word d Label) : make (labels u) (tests u) = u :=
  List.ofFn_get u

theorem make_append (l : Fin n → Label) (f : Fin n → Window d)
    (b : Fin m → Label) (g : Fin m → Window d) :
    make l f ++ make b g = make (Fin.append l b) (Fin.append f g) := by
  rw [make,make,← List.ofFn_fin_append,make]
  congr 1
  funext i
  induction i using Fin.addCases <;> simp

theorem make_cons (l : Fin (n+1) → Label) (f : Fin (n+1) → Window d) :
    make l f = (l 0,f 0) :: make (fun i => l i.succ) (fun i => f i.succ) :=
  List.ofFn_succ

def adjointLetter (a : JointField.Letter d Label) : JointField.Letter d Label :=
  (a.1,JointField.conjugate a.2)

theorem conjugate_apply (f : Window d) (x : Point d) : JointField.conjugate f x = conj (f x) := rfl

theorem adjointLetter_involutive (a : JointField.Letter d Label) :
    adjointLetter (adjointLetter a) = a := by
  refine Prod.ext rfl ?_
  exact SchwartzMap.ext fun x => starRingEnd_self_apply (a.2 x)

def reverseAdjoint (u : Word d Label) : Word d Label := u.reverse.map adjointLetter

theorem reverseAdjoint_append (u v : Word d Label) :
    reverseAdjoint (u ++ v) = reverseAdjoint v ++ reverseAdjoint u := by
  simp only [reverseAdjoint,List.reverse_append,List.map_append]

theorem reverseAdjoint_cons (a : JointField.Letter d Label) (u : Word d Label) :
    reverseAdjoint (a :: u) = reverseAdjoint u ++ [adjointLetter a] := by
  simp [reverseAdjoint]

theorem reverseAdjoint_reverseAdjoint (u : Word d Label) :
    reverseAdjoint (reverseAdjoint u) = u := by
  induction u with
  | nil => rfl
  | cons a u h =>
    rw [reverseAdjoint_cons,reverseAdjoint_append,h]
    simp [reverseAdjoint,adjointLetter_involutive]

def reverseTests (f : Fin n → Window d) (i : Fin n) := JointField.conjugate (f i.rev)

private theorem reverse_ofFn {α : Type*} (f : Fin n → α) :
    (List.ofFn f).reverse = List.ofFn (fun i => f i.rev) := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  ext
  simp [Fin.val_rev]
  omega

theorem reverseAdjoint_make (l : Fin n → Label) (f : Fin n → Window d) :
    reverseAdjoint (make l f) = make (l ∘ Fin.rev) (reverseTests f) := by
  rw [reverseAdjoint,make,reverse_ofFn,List.map_ofFn]
  rfl

theorem reverseTests_tensor (f : Fin n → Window d) (x : Config d n) :
    SchwartzMap.productTensor (reverseTests f) x =
      conj (SchwartzMap.productTensor f (x ∘ Fin.rev)) := by
  rw [SchwartzMap.productTensor_apply,SchwartzMap.productTensor_apply,map_prod,
    ← Equiv.prod_comp Fin.revPerm]
  simp only [reverseTests,Fin.revPerm_apply,conjugate_apply,Function.comp_apply,Fin.rev_rev]

theorem adjointTensor (f : Fin n → Window d) (g : Fin m → Window d) :
    IsAdjointTensor (SchwartzMap.productTensor f) (SchwartzMap.productTensor g)
      (SchwartzMap.productTensor (Fin.append (reverseTests f) g)) := by
  intro x
  have h := reverseTests_tensor f (fun i => x (Fin.castAdd m i))
  rw [SchwartzMap.productTensor_apply] at h
  rw [SchwartzMap.productTensor_apply,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,h,Function.comp_apply,SchwartzMap.productTensor_apply]

def moment (W : JointDistribution d Label) (u : Word d Label) : ℂ :=
  W u.length (labels u) (SchwartzMap.productTensor (tests u))

private theorem moment_eq (W : JointDistribution d Label) (u : Word d Label)
    (l : Fin n → Label) (f : Fin n → Window d) (h : u.length = n)
    (hg : ∀ i, u.get (Fin.cast h.symm i) = (l i,f i)) :
    moment W u = W n l (SchwartzMap.productTensor f) := by
  subst n
  have hl : labels u = l := funext fun i => congrArg Prod.fst (hg i)
  have hf : tests u = f := funext fun i => congrArg Prod.snd (hg i)
  rw [moment,hl,hf]

theorem moment_make (W : JointDistribution d Label) (l : Fin n → Label) (f : Fin n → Window d) :
    moment W (make l f) = W n l (SchwartzMap.productTensor f) := by
  apply moment_eq W _ _ _ List.length_ofFn
  intro i
  simp

theorem moment_pair (W : JointDistribution d Label) (u v : Word d Label) :
    moment W (reverseAdjoint u ++ v) =
      W (u.length + v.length) (Fin.append (labels u ∘ Fin.rev) (labels v))
        (SchwartzMap.productTensor (Fin.append (reverseTests (tests u)) (tests v))) := by
  rw [← moment_make,← make_append,← reverseAdjoint_make,make_labels_tests,make_labels_tests]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
