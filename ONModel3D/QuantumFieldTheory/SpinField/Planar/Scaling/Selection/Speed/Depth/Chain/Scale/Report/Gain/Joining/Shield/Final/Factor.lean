module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Marginal

/-! Invert the local scalar gas in the two arguments of a physical bilinear reading independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset hiding convolution
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

variable {l : Finset Site → E} {r : Finset Site → F}
    {f g : Finset Site → G} (J : E →ₗ[ℂ] F →ₗ[ℂ] G)

theorem unique (h : Regular t a X)
    (he : ∀ Y ⊆ X, convolution t a g Y = f Y) : divide t a f X = g X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    have hs : ∑ Y ∈ X.ssubsets, marginal t a X Y • divide t a f Y =
        ∑ Y ∈ X.ssubsets, marginal t a X Y • g Y := by
      refine sum_congr rfl fun Y hy => ?_
      have hu := mem_ssubsets.mp hy
      rw [ih Y hu (fun Z hz => h Z (hz.trans hu.1)) (fun Z hz => he Z (hz.trans hu.1))]
    rw [recurrence,hs,← he X Subset.rfl,convolution,
      ← add_sum_erase _ _ (mem_powerset.mpr (Subset.refl X)),diagonal]
    change (pressure t a X)⁻¹ • (pressure t a X • g X +
      (∑ Y ∈ X.ssubsets, marginal t a X Y • g Y) - _) = _
    rw [add_sub_cancel_right,inv_smul_smul₀ (h X Subset.rfl)]

theorem convolution_union (hd : Disjoint X Y) (h : Multiplicative a X Y)
    (he : ∀ P ⊆ X, ∀ Q ⊆ Y, f (P ∪ Q) = J (l P) (r Q)) :
    convolution t a f (X ∪ Y) = J (convolution t a l X) (convolution t a r Y) := by
  rw [convolution,convolution,convolution,rectangle hd,map_sum J,LinearMap.sum_apply]
  refine sum_congr rfl fun P hp => ?_
  rw [map_sum]
  refine sum_congr rfl fun Q hq => ?_
  rw [marginal_union hd h (mem_powerset.mp hp) (mem_powerset.mp hq),
    he _ (mem_powerset.mp hp) _ (mem_powerset.mp hq),map_smul J,LinearMap.smul_apply,
    map_smul,smul_smul]

theorem divide_union (hd : Disjoint X Y) (h : Multiplicative a X Y)
    (hr : Regular t a (X ∪ Y))
    (he : ∀ P ⊆ X, ∀ Q ⊆ Y, f (P ∪ Q) = J (l P) (r Q)) :
    divide t a f (X ∪ Y) = J (divide t a l X) (divide t a r Y) := by
  let y := fun Z => J (divide t a l (Z ∩ X)) (divide t a r (Z ∩ Y))
  have hy : ∀ P ⊆ X, ∀ Q ⊆ Y, y (P ∪ Q) = J (divide t a l P) (divide t a r Q) := by
    intro P hp Q hq
    obtain ⟨ha,hb⟩ := members hd hp hq
    unfold y
    rw [ha,hb]
  refine Eq.trans (unique (g := y) hr ?_) (hy X Subset.rfl Y Subset.rfl)
  intro Z hz
  let P := Z ∩ X
  let Q := Z ∩ Y
  have hP : P ⊆ X := inter_subset_right
  have hQ : Q ⊆ Y := inter_subset_right
  have hv : P ∪ Q = Z := (inter_union_distrib_left ..).symm.trans (inter_eq_left.mpr hz)
  have hm : Multiplicative a P Q := fun _ hp _ hq => h _ (hp.trans hP) _ (hq.trans hQ)
  rw [← hv,convolution_union J (hd.mono hP hQ) hm
    (fun _ hp _ hq => hy _ (hp.trans hP) _ (hq.trans hQ)),
    recover (hr P (hP.trans subset_union_left)),recover (hr Q (hQ.trans subset_union_right)),
    he P hP Q hQ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
