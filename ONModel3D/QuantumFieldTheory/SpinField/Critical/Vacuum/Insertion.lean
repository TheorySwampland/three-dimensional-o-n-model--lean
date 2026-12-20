module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Positive

/-! A varying test between fixed words. The product tensor is linear
in that slot and jointly continuous, including when the insertion
occurs once in each half of the quadratic form. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped ComplexConjugate

variable {d n m : ℕ} {Label : Type*}

theorem make_prepend (a : Label) (f : Window d) (l : Fin n → Label) (g : Fin n → Window d) :
    make (Fin.cons a l) (Fin.cons f g) = (a,f) :: make l g := by
  rw [make_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem pairing_make (W : JointDistribution d Label) (l : Fin n → Label) (f : Fin n → Window d)
    (b : Fin m → Label) (g : Fin m → Window d) :
    pairing W (make l f) (make b g) =
      W (n+m) (Fin.append (l ∘ Fin.rev) b)
        (SchwartzMap.productTensor (Fin.append (reverseTests f) g)) := by
  rw [pairing,reverseAdjoint_make,make_append,moment_make]

theorem pairing_prepend (W : JointDistribution d Label) (a : Label) (f : Window d)
    (u v : Word d Label) :
    pairing W u ((a,f) :: v) =
      W (u.length + (v.length+1)) (Fin.append (labels u ∘ Fin.rev) (Fin.cons a (labels v)))
        (SchwartzMap.productTensor (Fin.append (reverseTests (tests u)) (Fin.cons f (tests v)))) := by
  rw [← pairing_make,make_prepend,make_labels_tests,make_labels_tests]

private theorem update_middle {α : Type*} (u : Fin n → α) (v : Fin m → α) (a b : α) :
    Function.update (Fin.append u (Fin.cons a v)) (Fin.natAdd n 0) b =
      Fin.append u (Fin.cons b v) := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    have h : i.castAdd (m+1) ≠ Fin.natAdd n (0 : Fin (m+1)) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
      omega
    rw [Function.update_of_ne h,Fin.append_left,Fin.append_left]
  | right i =>
    induction i using Fin.cases with
    | zero => rw [Function.update_self,Fin.append_right,Fin.cons_zero]
    | succ i =>
      have h : Fin.natAdd n i.succ ≠ Fin.natAdd n 0 := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      rw [Function.update_of_ne h,Fin.append_right,Fin.append_right,Fin.cons_succ,Fin.cons_succ]

theorem pairing_prepend_add (W : JointDistribution d Label) (a : Label)
    (u v : Word d Label) (f g : Window d) :
    pairing W u ((a,f+g) :: v) = pairing W u ((a,f) :: v) + pairing W u ((a,g) :: v) := by
  have h := SchwartzMap.productTensor_update_add (Fin.natAdd u.length 0)
    (Fin.append (reverseTests (tests u)) (Fin.cons f (tests v))) f g
  simp only [update_middle] at h
  rw [pairing_prepend,pairing_prepend,pairing_prepend,h,map_add]

theorem pairing_prepend_smul (W : JointDistribution d Label) (a : Label)
    (u v : Word d Label) (c : ℂ) (f : Window d) :
    pairing W u ((a,c • f) :: v) = c * pairing W u ((a,f) :: v) := by
  have h := SchwartzMap.productTensor_update_smul (Fin.natAdd u.length 0)
    (Fin.append (reverseTests (tests u)) (Fin.cons f (tests v))) c f
  simp only [update_middle] at h
  rw [pairing_prepend,pairing_prepend,h,map_smul,smul_eq_mul]

theorem continuous_reverseTests :
    Continuous (reverseTests (d := d) (n := n)) :=
  continuous_pi fun i => JointField.conjugate.continuous.comp (continuous_apply i.rev)

theorem continuous_insertTests (v : Fin n → Window d) :
    Continuous fun f : Window d => (Fin.cons f v : Fin (n+1) → Window d) := by
  apply continuous_pi
  intro i
  induction i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact continuous_id
  | succ i =>
    simp only [Fin.cons_succ]
    exact continuous_const

theorem continuous_pairing_prepend (W : JointDistribution d Label) (a : Label)
    (u : Word d Label) :
    Continuous fun f : Window d => pairing W ((a,f) :: u) ((a,f) :: u) := by
  let l : Fin (u.length+1) → Label := Fin.cons a (labels u)
  let T (f : Window d) : Fin (u.length+1) → Window d := Fin.cons f (tests u)
  have ht : Continuous T := continuous_insertTests _
  have h : Continuous (fun f => Fin.append (reverseTests (T f)) (T f)) :=
    (Fin.continuous_append _ _).comp ((continuous_reverseTests.comp ht).prodMk ht)
  have he := (W _ (Fin.append (l ∘ Fin.rev) l)).continuous.comp
    (SchwartzMap.productTensor_continuous.comp h)
  refine he.congr fun f => ?_
  change W _ (Fin.append (l ∘ Fin.rev) l) (SchwartzMap.productTensor
    (Fin.append (reverseTests (T f)) (T f))) = _
  rw [← pairing_make]
  simp only [l,T,make_prepend,make_labels_tests]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
