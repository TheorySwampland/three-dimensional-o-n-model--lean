module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Bilinear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Color

/-! The positive real reference uses component zero. Transport it to either signed component by reindexing the actual two-record experiment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis

open Finset Real TreeJet WordJet PowerSeries
open Expense (Colored Commutes Invariant Same)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {P : Kernel Ω I} {T : Kernel Ω J}
    {f : Fin 2 → I → Direction} {g : Fin 2 → J → Direction}
    {a : Group3 → Equiv.Perm Ω} {e : Group3 → Equiv.Perm I} {d : Group3 → Equiv.Perm J}
    {k : ℕ} {r : ℝ}

def swap (i : Fin 2) : Group3 := (1,⟨Equiv.swap 0 i,fun _ => false⟩)

omit [Fintype Ω] in
theorem same (i : Fin 2) (h : Commutes P (a (swap i)) (e (swap i)))
    (hf : Colored e k f) (x : Ω) :
    Same k (report P (f i) (a (swap i) x)) (report P (f 0) x) := by
  intro n hn
  simp only [report,map_sum,coeff_C_mul]
  symm
  refine Fintype.sum_equiv (e (swap i)) _ _ fun z => ?_
  have he := hf (swap i) rfl 0 z n hn
  change coeff n (f (Equiv.swap 0 i 0) (e (swap i) z)) = coeff n (C 1 * f 0 z) at he
  rw [Equiv.swap_apply_left,map_one,one_mul] at he
  rw [h x z,he]

theorem paired_same (i : Fin 2)
    (hq : ∀ s : Group3, s.1 = 1 → Invariant Q k (a s))
    (hp : ∀ s : Group3, s.1 = 1 → Commutes P (a s) (e s))
    (ht : ∀ s : Group3, s.1 = 1 → Commutes T (a s) (d s))
    (hf : Colored e k f) (hg : Colored d k g) :
    Same k (paired Q P T (f i) (g i)) (paired Q P T (f 0) (g 0)) := by
  intro n hn
  simp only [paired,Model.law,Pi.mul_apply,map_sum]
  symm
  refine Fintype.sum_equiv (a (swap i)) _ _ fun x => ?_
  exact ((hq (swap i) rfl x).mul ((same i (hp _ rfl) hf x).mul
    (same i (ht _ rfl) hg x)) n hn).symm

theorem reference (i : Fin 2)
    (hq : ∀ s : Group3, s.1 = 1 → Invariant Q k (a s))
    (hp : ∀ s : Group3, s.1 = 1 → Commutes P (a s) (e s))
    (ht : ∀ s : Group3, s.1 = 1 → Commutes T (a s) (d s))
    (hf : Colored e k f) (hg : Colored d k g)
    (h : paired Q P T (f 0) (g 0) = 1) (r : ℝ) :
    testNorm k r (paired Q P T (f i) (g i)-1) = 0 := by
  rw [(paired_same i hq hp ht hf hg).test,h,sub_self,map_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis
end
