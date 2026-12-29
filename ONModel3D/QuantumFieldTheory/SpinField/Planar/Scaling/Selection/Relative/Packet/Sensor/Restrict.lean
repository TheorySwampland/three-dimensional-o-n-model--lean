module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Step

/-! Marginalizing an independent array to any list of distinct
addresses commutes with its subsequent private transition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open UniqueCFT.Report
open scoped Classical

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J]

theorem restrict (f : I → Law A) (ι : J → I) (hι : Function.Injective ι)
    (K : (J → A) → Law B) :
    (Law.array f).bind (fun x => K (x ∘ ι)) = (Law.array (f ∘ ι)).bind K := by
  let R := ↥(Set.range ι)ᶜ
  let e : J ⊕ R ≃ I := (Equiv.sumCongr (Equiv.ofInjective ι hι)
    (Equiv.refl R)).trans (Equiv.Set.sumCompl (Set.range ι))
  let E := (e.symm.arrowCongr (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow J R A)
  let q := Law.array fun j : R => f j.val
  have h (x : I → A) :
      (Law.array f).mass x = (Law.array (f ∘ ι)).mass (E x).1 * q.mass (E x).2 := by
    change (∏ i, (f i).mass (x i)) = _
    rw [← e.prod_comp (fun i => (f i).mass (x i)),Fintype.prod_sum_type]
    rfl
  ext b
  simp only [Law.bind_mass,Law.mean]
  calc
    _ = ∑ y : (J → A) × (R → A),
        (Law.array (f ∘ ι)).mass y.1 * q.mass y.2 * (K y.1).mass b := by
      refine Fintype.sum_equiv E _ _ fun x => ?_
      rw [h x]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul,← Finset.mul_sum,q.total,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end
