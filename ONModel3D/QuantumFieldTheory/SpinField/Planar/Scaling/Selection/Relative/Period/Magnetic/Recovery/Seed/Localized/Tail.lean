module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Shift
import Mathlib.Tactic.Linarith

/-! Distribute the independent alphabet choices over the satellite slots while retaining the packed input in the first slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Filter Finset
open scoped Topology Classical

open UniqueCFT.Rigidity.Arc (Jet)
open Power (shift)
open Recovery.Local (multiply)
variable {n k : ℕ} {X Y I : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def tailType (I : Type) (k : ℕ) : Fin (k+1) → Type := Fin.cases Unit (fun _ => I)

instance tailFintype [Fintype I] (i : Fin (k+1)) : Fintype (tailType I k i) :=
  Fin.cases (motive := fun j => Fintype (tailType I k j))
    (inferInstanceAs (Fintype Unit)) (fun _ => inferInstanceAs (Fintype I)) i

theorem tail_vector [Fintype I]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (c : Fin k → I → Jet ℂ n) (x : Fin k → I → Values n X) (v : Values n X) :
    multiply n f (Fin.cons v (fun i => vector (c i) (x i))) =
      vector (fun σ : Fin k → I => ∏ i, c i (σ i))
        (fun σ => multiply n f (Fin.cons v (fun i => x i (σ i)))) := by
  let α := tailType I k
  let d : ∀ i, α i → Jet ℂ n := Fin.cases (fun _ => 1) c
  let y : ∀ i, α i → Values n X := Fin.cases (fun _ => v) x
  have he : Fin.cons v (fun i => vector (c i) (x i)) = fun i => vector (d i) (y i) := by
    funext i
    cases i using Fin.cases with
    | zero => exact (vector_unit _).symm
    | succ i => rfl
  rw [he,multiply_vector f d y]
  let e : (∀ i, α i) ≃ (Fin k → I) :=
    { toFun := fun σ i => σ i.succ
      invFun := fun σ => Fin.cons (α := α) () σ
      left_inv := fun σ => by
        funext i
        cases i using Fin.cases with
        | zero => exact Subsingleton.elim (α := Unit) _ _
        | succ i => rfl
      right_inv := fun _ => rfl }
  funext l
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have hc : (∏ i, d i (σ i)) = ∏ i, c i (e σ i) := by
    rw [Fin.prod_univ_succ,show d 0 (σ 0) = 1 from rfl,one_mul]
    rfl
  have hx : (fun i => y i (σ i)) = Fin.cons v (fun i => x i (e σ i)) := by
    funext i
    cases i using Fin.cases <;> rfl
  dsimp only
  rw [hc,hx]

theorem tail_shift (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (a : Jet ℂ n) (x : Fin k → Values n X) (v : Values n X)
    (T : Values n (Y →L[ℝ] ℝ)) :
    pair T (multiply n f (Fin.cons v (fun i => shift a (x i)))) =
      a^k * pair T (multiply n f (Fin.cons v x)) := by
  have he (i) : shift a (x i) = vector (fun _ : Unit => a) (fun _ => x i) := by
    funext l
    rw [Power.shift_at,vector,Fintype.sum_unique (ι := Unit)]
  simp_rw [he]
  rw [tail_vector,pair_vector,Fintype.sum_unique (ι := Fin k → Unit),prod_const,card_univ,Fintype.card_fin]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
