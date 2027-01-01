module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Distribute

/-! Distribute a jet combination in the head slot while fixing all remaining inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open MvPowerSeries Finset
open Magnetic.Germ (sample specialize formal)
open scoped Classical Matrix

variable {ι I J X : Type} {M n : ℕ} [NormedAddCommGroup X] [NormedSpace ℝ X]


variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

theorem vector_unit (x : Values n X) : vector (fun _ : Unit => (1 : Jet ℂ n)) (fun _ => x) = x := by
  funext l
  simpa only [vector,blend,Fintype.sum_unique,one_mul] using congrFun (blend_basis x) l

def headType (I : Type) (k : ℕ) : Fin (k+1) → Type := Fin.cases I (fun _ => Unit)

instance headFintype [Fintype I] (i : Fin (k+1)) : Fintype (headType I k i) :=
  Fin.cases (motive := fun j => Fintype (headType I k j))
    (inferInstanceAs (Fintype I)) (fun _ => inferInstanceAs (Fintype Unit)) i

theorem head_vector [Fintype I] (f : ContinuousMultilinearMap ℝ (fun _ : Fin (k+1) => X) Y)
    (c : I → Jet ℂ n) (x : I → Values n X) (W : Fin k → Values n X) :
    Local.multiply n f (Fin.cons (vector c x) W) =
      vector c (fun i => Local.multiply n f (Fin.cons (x i) W)) := by
  let α := headType I k
  let d : ∀ i, α i → Jet ℂ n := Fin.cases c (fun _ _ => 1)
  let y : ∀ i, α i → Values n X := Fin.cases x (fun i _ => W i)
  have he : Fin.cons (vector c x) W = fun i => vector (d i) (y i) := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact (vector_unit _).symm
  rw [he,multiply_vector f d y]
  let e : (∀ i, α i) ≃ I :=
    { toFun := fun σ => σ 0
      invFun := fun a => Fin.cons (α := α) a (fun _ => ())
      left_inv := fun σ => by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => exact Subsingleton.elim (α := Unit) _ _
      right_inv := fun _ => rfl }
  funext l
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  have hc : (∏ i, d i (σ i)) = c (e σ) := by
    rw [Fin.prod_univ_succ,show (∏ i : Fin k, d i.succ (σ i.succ)) = 1 from prod_eq_one fun _ _ => rfl,mul_one]
    rfl
  have hx : (fun i => y i (σ i)) = Fin.cons (x (e σ)) W := by
    funext i
    cases i using Fin.cases <;> rfl
  dsimp only
  rw [hc,hx]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
