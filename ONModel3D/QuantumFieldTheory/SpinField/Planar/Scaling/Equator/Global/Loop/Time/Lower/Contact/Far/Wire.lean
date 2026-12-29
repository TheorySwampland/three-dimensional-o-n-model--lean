module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Copy

/-! The exchanged array places the two measured actions on different copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far

open Matrix Light.Wave
open scoped Kronecker

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- An amplitude with exchanged right labels and a common operator on the two unused coordinates. -/
def Wired (v : Space (I × J) K) (W : Matrix (K × K) (K × K) ℂ) (L : Space (I × J) K →L[ℂ] Space ((I × J) × K) ((I × J) × K)) : Prop :=
  ∀ (x : Space (I × J) K) (i : I) (j : J) (k : K) (i' : I) (j' : J) (k' : K),
    L x (((i,j),k),((i',j'),k')) =
      ∑ b : K × K, W (k,k') b * (x ((i,j'),b.1) * v ((i',j),b.2))

omit [DecidableEq I] in
private theorem west_sum (X : Matrix I I ℂ) (f : (I × J) × K → ℂ) (i : I) (j : J) (k : K) :
    (∑ a, ((X ⊗ₖ (1 : Matrix J J ℂ)) ⊗ₖ (1 : Matrix K K ℂ)) ((i,j),k) a * f a) =
      ∑ a : I, X i a * f ((a,j),k) := by
  simp [Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul]

omit [DecidableEq J] in
private theorem east_sum (X : Matrix J J ℂ) (f : (I × J) × K → ℂ) (i : I) (j : J) (k : K) :
    (∑ a, (((1 : Matrix I I ℂ) ⊗ₖ X) ⊗ₖ (1 : Matrix K K ℂ)) ((i,j),k) a * f a) =
      ∑ a : J, X j a * f ((i,a),k) := by
  simp [Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,mul_ite,ite_mul]

private theorem west_eval (X : Matrix I I ℂ) (x : Space (I × J) K) (i : I) (j : J) (k : K) :
    Light.Wave.west J K X x ((i,j),k) = ∑ a : I, X i a * x ((a,j),k) :=
  west_sum X x i j k

private theorem east_eval (X : Matrix J J ℂ) (x : Space (I × J) K) (i : I) (j : J) (k : K) :
    Light.Wave.east I K X x ((i,j),k) = ∑ a : J, X j a * x ((i,a),k) :=
  east_sum X x i j k

private theorem wire_sum {S B : Type*} [Fintype S] [Fintype B]
    (w : B → ℂ) (t : S → ℂ) (u : S → B → ℂ) (c : B → ℂ) :
    (∑ b, w b * ((∑ a, t a * u a b) * c b)) =
      ∑ a, t a * (∑ b, w b * (u a b * c b)) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

theorem Wired.west {v : Space (I × J) K} {W : Matrix (K × K) (K × K) ℂ}
    {L : Space (I × J) K →L[ℂ] Space ((I × J) × K) ((I × J) × K)} (h : Wired v W L) (X : Matrix I I ℂ) (x : Space (I × J) K) :
    L (Light.Wave.west J K X x) = first (Light.Wave.west J K X) (L x) :=
  PiLp.ext (p := 2) (ι := ((I × J) × K) × ((I × J) × K))
    (x := L (Light.Wave.west J K X x)) (y := first (Light.Wave.west J K X) (L x))
    fun ⟨⟨⟨i,j⟩,k⟩,⟨⟨i',j'⟩,k'⟩⟩ =>
    calc
      _ = ∑ b, W (k,k') b * (Light.Wave.west J K X x ((i,j'),b.1) * v ((i',j),b.2)) :=
        h _ i j k i' j' k'
      _ = ∑ b, W (k,k') b * ((∑ a, X i a * x ((a,j'),b.1)) * v ((i',j),b.2)) := by
        simp only [west_eval]
      _ = ∑ a, X i a * (∑ b, W (k,k') b * (x ((a,j'),b.1) * v ((i',j),b.2))) :=
        wire_sum (W (k,k')) (X i) (fun a b => x ((a,j'),b.1)) (fun b => v ((i',j),b.2))
      _ = ∑ a : I, X i a * L x (((a,j),k),((i',j'),k')) := by simp only [h x]
      _ = _ := by
        rw [first_apply]
        simp only [Light.Wave.west,Light.Wave.rows,StarAlgEquiv.symm_apply_apply]
        exact (west_sum X (fun a => L x (a,((i',j'),k'))) i j k).symm

theorem Wired.east {v : Space (I × J) K} {W : Matrix (K × K) (K × K) ℂ}
    {L : Space (I × J) K →L[ℂ] Space ((I × J) × K) ((I × J) × K)} (h : Wired v W L) (X : Matrix J J ℂ) (x : Space (I × J) K) :
    L (Light.Wave.east I K X x) = second (Light.Wave.east I K X) (L x) :=
  PiLp.ext (p := 2) (ι := ((I × J) × K) × ((I × J) × K))
    (x := L (Light.Wave.east I K X x)) (y := second (Light.Wave.east I K X) (L x))
    fun ⟨⟨⟨i,j⟩,k⟩,⟨⟨i',j'⟩,k'⟩⟩ =>
    calc
      _ = ∑ b, W (k,k') b * (Light.Wave.east I K X x ((i,j'),b.1) * v ((i',j),b.2)) :=
        h _ i j k i' j' k'
      _ = ∑ b, W (k,k') b * ((∑ a, X j' a * x ((i,a),b.1)) * v ((i',j),b.2)) := by
        simp only [east_eval]
      _ = ∑ a, X j' a * (∑ b, W (k,k') b * (x ((i,a),b.1) * v ((i',j),b.2))) :=
        wire_sum (W (k,k')) (X j') (fun a b => x ((i,a),b.1)) (fun b => v ((i',j),b.2))
      _ = ∑ a : J, X j' a * L x (((i,j),k),((i',a),k')) := by simp only [h x]
      _ = _ := by
        rw [second_apply]
        simp only [Light.Wave.east,Light.Wave.rows,StarAlgEquiv.symm_apply_apply]
        exact (east_sum X (fun a => L x (((i,j),k),a)) i' j' k').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Far
end
