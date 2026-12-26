module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect

/-! The removal inequality for the regular table gives a nonnegative
four-point defect for any four windows. Adding nonnegative windows
to repeated positive and negative labels can only increase it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision

variable {μ : FieldLaw 2} {a b f g u v : RealTest}

theorem window_add (hf : Window f) (hg : Window g) : Window (f + g) :=
  ⟨hf.1.add hg.1, fun x => add_nonneg (hf.2 x) (hg.2 x)⟩

theorem RegularLaw.defect_nonneg (hm : RegularLaw μ) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) : 0 ≤ defect μ f g u v := by
  let p : Label := ⟨f,hf⟩
  let q : Label := ⟨g,hg⟩
  let x : Label := ⟨u,hu⟩
  let y : Label := ⟨v,hv⟩
  have h := hm.stable.remove p [q] [x,y]
  change (table μ [p,q] [x,y]).re ≤ ∑ j : Fin 2,
    (table μ [p] [[x,y].get j]).re * (table μ [q] ([x,y].eraseIdx j.val)).re at h
  rw [Fin.sum_univ_two] at h
  exact sub_nonneg.mpr h

private theorem increase (hm : RegularLaw μ) (ha : Window a) (hf : Window f)
    (hu : Window u) (hv : Window v) :
    defect μ f f u v ≤ defect μ (a+f) (a+f) u v := by
  rw [defect_add_left hm.products, defect_comm_left μ f (a+f), defect_add_left hm.products a f f]
  exact le_add_of_nonneg_of_le (hm.defect_nonneg ha (window_add ha hf) hu hv)
    (le_add_of_nonneg_left (hm.defect_nonneg ha hf hu hv))

theorem RegularLaw.defect_increment (hm : RegularLaw μ) (ha : Window a) (hb : Window b)
    (hf : Window f) : defect μ f f f f ≤ defect μ (a+f) (a+f) (b+f) (b+f) := by
  refine le_trans ?_ (increase hm ha hf (window_add hb hf) (window_add hb hf))
  rw [defect_swap μ f f (b+f) (b+f)]
  exact increase hm hb hf hf hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
