module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Commutation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Color
import Mathlib.Tactic.FinCases

/-! Simultaneous sign reversal gives parity at every radial step. Reflection and exchange remove the mixed colors and identify both diagonal observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Critical (Spacing)
open Recovery.Letter.Restart.Symmetry (Signed)

variable {J : Type} [CommRing J] [Algebra ℝ J] {B : Spacing}
    {L : Space J →ₗ[J] J} {g : Signed (Fin 2)} {x : Fin 2 → Space J}

def mirror : Signed (Fin 2) := ⟨1,fun i => decide (i = 0)⟩

def swap : Signed (Fin 2) := ⟨Equiv.swap 0 1,fun _ => false⟩

def Keeps (L : Space J →ₗ[J] J) (g : Signed (Fin 2)) : Prop :=
  ∀ y, L (sign J g y) = L y

def Carries (x : Fin 2 → Space J) (g : Signed (Fin 2)) : Prop :=
  ∀ i, sign J g (x i) = algebraMap ℝ J (g.sign i) • x (g.perm i)

theorem Carries.read (hx : Carries x g) (hL : Keeps L g) (i : Fin 2) (n : ℕ)
    {O P : Family} {a : J} (he : sign J g (word J O) = a • word J P) :
    view L O ((radial J B^n) (x i)) =
      (a * algebraMap ℝ J (g.sign i)) * view L P ((radial J B^n) (x (g.perm i))) := by
  change L (word J O * _) = _ * L (word J P * _)
  rw [← hL,map_mul,he,sign_radial,hx,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_smul,smul_eq_mul]

private theorem vanished {z : J} (h : z = -z) : z = 0 := by
  have he : (2 : ℝ) • z = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp he).resolve_left two_ne_zero

theorem Carries.polar (hx : Carries x negative) (hL : Keeps L negative)
    (i : Fin 2) (hi : x i ∈ inside J) : Polar L B (x i) := by
  refine ⟨hi,fun O _ he n => vanished ?_⟩
  have hh := hx.read (B := B) hL i n (sign_negative J O)
  simpa only [he.neg_one_pow,negative,Signed.sign,ite_true,map_neg,map_one,one_mul,neg_one_mul,
    Equiv.Perm.one_apply] using hh

theorem word_leaf (J : Type) [CommRing J] (p : Sphere) (i : Fin 2) :
    word J (leaf (p,i)) = token J (p.1,p.2,i) := by
  change (∏ _ : Fin 1, token J (p.1,p.2,i)) = _
  rw [Fin.prod_univ_one]

theorem Carries.probe (hx : Carries x g) (hL : Keeps L g) (p : Sphere)
    (i j : Fin 2) (n : ℕ) :
    view L (leaf (p,i)) ((radial J B^n) (x j)) =
      (algebraMap ℝ J (g.sign i) * algebraMap ℝ J (g.sign j)) *
        view L (leaf (p,g.perm i)) ((radial J B^n) (x (g.perm j))) := by
  apply hx.read hL
  rw [word_leaf,word_leaf,sign_token]

theorem Carries.off (hx : Carries x mirror) (hL : Keeps L mirror) (p : Sphere)
    (i j : Fin 2) (hij : i ≠ j) (n : ℕ) :
    view L (leaf (p,i)) ((radial J B^n) (x j)) = 0 := by
  apply vanished
  have h := hx.probe (B := B) hL p i j n
  fin_cases i <;> fin_cases j <;> first | contradiction | simpa [mirror,Signed.sign] using h

theorem Carries.equal (hx : Carries x swap) (hL : Keeps L swap) (p : Sphere)
    (i j : Fin 2) (n : ℕ) :
    view L (leaf (p,i)) ((radial J B^n) (x i)) = view L (leaf (p,j)) ((radial J B^n) (x j)) := by
  have h := hx.probe (B := B) hL p i i n
  fin_cases i <;> fin_cases j <;> first | rfl | simpa [swap,Signed.sign] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
