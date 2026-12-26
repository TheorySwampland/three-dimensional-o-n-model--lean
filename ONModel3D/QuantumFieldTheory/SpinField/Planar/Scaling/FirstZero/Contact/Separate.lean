module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Word.Motion

/-! On disjoint supports the real component identity applies termwise
to both charge blocks of the magnetic moment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Ball
open UniqueCFT.Kelvin (Good)

variable {μ : FieldLaw 2} {T : RealTest →ₗ[ℝ] RealTest} {h r : ℝ} {P N : List RealTest}

theorem separate (hm : HasProducts μ) (hs : Shape h r) (hi : Invariant μ T)
    (hp : Within (axialBall h r) P) (hn : Within (axialBall h r) N)
    (he : (P ++ N).Pairwise Apart) : diff μ T P N = 0 := by
  let f := Fin.append P.get N.get
  have hf : List.ofFn f = P ++ N := by rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  have hg (i) : Good (f i) := by
    apply hs.good
    apply hp.append hn
    rw [← hf]
    exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have hd : Separate f := by
    rw [← hf] at he
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_ofFn.mp he hlt
    · exact Disjoint.symm (List.pairwise_ofFn.mp he hlt)
  have ht : Fin.append (T ∘ P.get) (T ∘ N.get) = T ∘ f := by
    apply List.ofFn_injective
    rw [List.ofFn_fin_append, ← List.map_ofFn, ← List.map_ofFn, ← List.map_ofFn,
      hf, List.map_append, List.ofFn_get, List.ofFn_get]
  rw [diff, sub_eq_zero, ← List.ofFn_get P, ← List.ofFn_get N, List.map_ofFn, List.map_ofFn,
    Word.expansion hm, Word.expansion hm, ht]
  exact Finset.sum_congr rfl fun l _ => congrArg (fun t : ℝ => _ * (t : ℂ)) (hi l f hg hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
