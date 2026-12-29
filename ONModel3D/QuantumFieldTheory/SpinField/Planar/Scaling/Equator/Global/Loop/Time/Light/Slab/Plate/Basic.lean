module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Glue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Scale

/-! # Open transfer matrices at arbitrary cuts of a periodic sequence -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate

open Matrix
open Chess (openPath)
open scoped ComplexOrder Matrix Matrix.Norms.L2Operator


variable {I : Type*} {N : ℕ}

/-- Read h successive edges starting at an arbitrary integer time. -/
def read (x : ZMod N → I) (a : ℤ) (h : ℕ) : Fin (h+1) → I :=
  fun i => x ((a : ZMod N) + i.val)

variable [Fintype I] [DecidableEq I] {K A B : Matrix I I ℂ}
  {a b : ℤ} {f g : (ZMod N → I) → ℂ} {h k : ℕ}

/-- A path observable together with its exact open transfer matrix. -/
def Realizes (K : Matrix I I ℂ) (a : ℤ) (h : ℕ)
    (f : (ZMod N → I) → ℂ) (A : Matrix I I ℂ) : Prop :=
  ∃ F : (Fin (h+1) → I) → ℂ, (∀ x, f x = F (read x a h)) ∧ openPath K h F = A

theorem Realizes.blank (K : Matrix I I ℂ) (hK : ∀ i j, K i j ≠ 0) (a : ℤ) (h : ℕ) :
    Realizes (N := N) K a h 1 (K^h) :=
  ⟨fun _ => 1,fun _ => rfl,Chess.openPath_blank K h hK⟩

theorem Realizes.mul (hf : Realizes K a h f A) (hg : Realizes K b k g B)
    (hb : b = a + h) :
    Realizes K a (h+k) (f*g) (A*B) := by
  obtain ⟨F,he,rfl⟩ := hf
  obtain ⟨G,hd,rfl⟩ := hg
  subst b
  rw [Chess.openPath_mul]
  refine ⟨_,?_,rfl⟩
  intro x
  rw [Pi.mul_apply,he x,hd x]
  unfold read
  simp only [Int.cast_add,Int.cast_natCast,Nat.cast_add,add_assoc]

theorem Realizes.offset (hf : Realizes K a h f A) (hab : (a : ZMod N) = b) :
    Realizes K b h f A := by
  obtain ⟨F,he,hA⟩ := hf
  refine ⟨F,fun x => ?_,hA⟩
  rw [he]
  unfold read
  simp only [hab]

variable [NeZero N]

def total (K : Matrix I I ℂ) (f : (ZMod N → I) → ℂ) : ℂ :=
  ∑ x : ZMod N → I, (∏ i, K (x i) (x (i+1))) * f x

theorem Realizes.trace (hf : Realizes K a h f A) (hh : h = N) :
    total K f = A.trace := by
  subst h
  obtain ⟨F,he,rfl⟩ := hf
  rw [total,Chess.trace_openPath]
  let e := (Equiv.addLeft (a:ZMod N)).symm.arrowCongr (Equiv.refl I)
  refine Fintype.sum_equiv e _ _ fun x => ?_
  rw [he]
  change _ = (∏ i, K (x ((a:ZMod N)+i)) (x ((a:ZMod N)+(i+1)))) * F (read x a N)
  congr 1
  symm
  simpa only [Equiv.coe_addLeft,add_assoc] using
    Equiv.prod_comp (Equiv.addLeft (a:ZMod N)) (fun i => K (x i) (x (i+1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Plate
end
