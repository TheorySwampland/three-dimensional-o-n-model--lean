module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Mask

/-! The finite change of variables separates the fictitious center from the true word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Finset Recovery.Layer.Band
open Recovery.Layer.Band.Tree (extract extra glue outer)
open Recovery.Letter (Word)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A : Type} {m n N : ℕ}

/-- Read the fictitious center separately from the true word formed by replacing it. -/
def mask_equiv (hm : m ≤ n) (hn : n ≤ N) :
    (Word A n × Word A m × (↥(outer n N) → A)) ≃ (Word A m × Word A N) where
  toFun w := (extract hm w.1, glue n N (glue m n w.2.1 (extra m w.1)) w.2.2)
  invFun w := (glue m n w.1 (extra m (extract hn w.2)), extract hm (extract hn w.2), extra n w.2)
  left_inv := by
    rintro ⟨y, x, z⟩
    simp only [Tree.extract_glue, Tree.extra_glue, Tree.glue_extract]
  right_inv := by
    rintro ⟨x, v⟩
    simp only [Tree.extract_glue, Tree.extra_glue, Tree.glue_extract]

theorem mask_total [Fintype A] (b : Law A) (hm : m ≤ n) (hn : n ≤ N)
    (f : Word A N → ℝ) :
    (∑ w : Word A n × Word A m × (↥(outer n N) → A),
      f (glue n N (glue m n w.2.1 (extra m w.1)) w.2.2) *
        ∏ i : ↥(box m), b.mass (extract hm w.1 i)) = ∑ v, f v := by
  let p : Law (Word A m) := Law.array fun _ : ↥(box m) => b
  calc
    _ = ∑ w : Word A m × Word A N, f w.2 * p.mass w.1 :=
      Fintype.sum_equiv (mask_equiv hm hn) _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      simp only [← mul_sum, p.total, mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
