module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Reach

/-! The measured inner inputs stay in the invariant sector after applying the inverse Gram matrix. Their direct observations form the normalized impulse sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain Book)
open scoped Classical

variable {ι κ J X : Type} [CommRing J] [Fintype κ] [Fintype ι]
    [AddCommGroup X] [Module J X]
    (a : Chain κ J X) (S : Matrix κ ι J) (P : Matrix ι κ J)

def trigger (j : ι) := a.D (S *ᵥ Pi.single j 1)

def pulses (n : ℕ) : Matrix ι ι J :=
  Matrix.of fun i j => direct a (row a P) (a.F (trigger a S j)) n i

def Enclosed : Prop := ∀ y n, S *ᵥ P *ᵥ a.row (a.F (S *ᵥ y)) n = a.row (a.F (S *ᵥ y)) n

variable (hs : ∀ y, P *ᵥ S *ᵥ y = y) (he : Enclosed a S P)
include hs he

theorem reflected (x : ι → J) : ∃ y, a.D (S *ᵥ x) = S *ᵥ y := by
  let G := P.mulVecLin.comp (a.gram.comp S.mulVecLin)
  let H := P.mulVecLin.comp (a.D.comp S.mulVecLin)
  have h (y) : H (G y) = y := by
    have hg := he y 0
    rw [Chain.row,pow_zero,one_apply_eq_self] at hg
    change P *ᵥ a.D (S *ᵥ P *ᵥ a.G (a.F (S *ᵥ y))) = y
    rw [hg,input_exact,hs]
  have hg := Print.of_product G H (mul_eq_one_comm.mp (Book.entry_mul H G h)) x
  change P *ᵥ a.G (a.F (S *ᵥ H x)) = x at hg
  refine ⟨H x,?_⟩
  have hy := he (H x) 0
  rw [Chain.row,pow_zero,one_apply_eq_self,hg] at hy
  rw [hy,input_exact]

theorem trigger_mem (j : ι) : ∃ y, trigger a S j = S *ᵥ y :=
  reflected a S P hs he _

theorem trigger_symmetry (j : ι) (n : ℕ) :
    S *ᵥ P *ᵥ a.row (a.F (trigger a S j)) n = a.row (a.F (trigger a S j)) n := by
  obtain ⟨y,hy⟩ := trigger_mem a S P hs he j
  rw [hy,he y n]

theorem impulse : Impulse (step a (row a P) S) (pulses a S P) := by
  constructor
  · ext i j
    change (P *ᵥ a.G ((a.T^0) (a.F (a.D (S *ᵥ Pi.single j 1))))) i = _
    rw [pow_zero,one_apply_eq_self,a.right,hs,Pi.single_apply,Matrix.one_apply]
  intro n
  ext i j
  have ht := congrFun (direct_step a (row a P) S P (trigger a S j)
    (trigger_symmetry a S P hs he j) n) i
  rw [Matrix.sum_apply]
  refine ht.symm.trans ?_
  rw [history,Finset.sum_apply,Nat.add_sub_cancel]
  exact sum_congr rfl fun k _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
