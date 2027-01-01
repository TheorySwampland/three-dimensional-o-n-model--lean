module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.History.Private

/-! Every iterated array of outputs is a sparse record at the corresponding later layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical Reference Finset
open Meet.Erase (inputs rows)
open Meet.Reading (project)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m b c n : ℕ} {K : Channel (width m) A} {S T : Finset Site}

theorem Sensed.advance {G : (↥T → A) → I → ℝ} (hg : Sensed K b n G) :
    Sensed K b (n+1) (S := K.support T) (I := I)
      (fun x i => ∑ y, (K.block T x).mass y * G y i) := by
  rw [Sensed]
  refine ⟨∅,empty_subset _,by simp,T,Subset.refl _,I,inferInstance,G,hg,
    fun j _ i => if j = i then 1 else 0,?_,?_⟩
  · exact fun j => ⟨fun _ _ => by dsimp only; split <;> simp,fun _ => by simp⟩
  funext x i
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

theorem Sensed.record (K : Channel (width m) A) (T : Finset Site) (t : ℕ)
    (ht : t + 1 ≤ n) :
    Sensed K T.card n (S := inputs K T t) (I := ↥T → A)
      (fun x i => (rows K T t x).mass i) := by
  induction t generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    have e := (copy (K := K) (n := n) (T := T) (Subset.refl _) (le_refl _)).advance
    simpa only [inputs,rows,show ∀ x : ↥T → A, project (Subset.refl T) x = x from fun _ => rfl,
      mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true] using e
  | succ t ih =>
    obtain _|n := n
    · omega
    simpa only [inputs,rows,Law.bind_mass,Law.mean] using (ih (n := n) (by omega)).advance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
