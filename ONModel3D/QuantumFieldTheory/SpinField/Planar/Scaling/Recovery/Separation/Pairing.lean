module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Error

/-! A magnetic projection onto a separating region preserves every
pairing between the two sides, including readings known only modulo
null sets. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open scoped InnerProductSpace

variable {Q : FieldLaw 2} {U V W : Set (Point 2)}

theorem Conditional.ae (h : Conditional Q U V W) {X Y : Field 2 → ℝ}
    (hx : AEStronglyMeasurable[info U] X Q.toMeasure)
    (hy : AEStronglyMeasurable[info V] Y Q.toMeasure)
    (hX : MemLp X 2 Q.toMeasure) (hY : MemLp Y 2 Q.toMeasure) :
    Q.toMeasure[X * Y | info W] =ᵐ[Q.toMeasure]
      Q.toMeasure[X | info W] * Q.toMeasure[Y | info W] := by
  have he := h _ _ hx.stronglyMeasurable_mk.measurable hy.stronglyMeasurable_mk.measurable
    ((memLp_congr_ae hx.ae_eq_mk).mp hX) ((memLp_congr_ae hy.ae_eq_mk).mp hY)
  exact (condExp_congr_ae (hx.ae_eq_mk.mul hy.ae_eq_mk)).trans
    (he.trans ((condExp_congr_ae hx.ae_eq_mk.symm).mul (condExp_congr_ae hy.ae_eq_mk.symm)))

theorem Conditional.pairing (h : Conditional Q U V W)
    {X v : Lp ℝ 2 Q.toMeasure}
    (hX : AEStronglyMeasurable[info U] X Q.toMeasure)
    (hv : AEStronglyMeasurable[info V] v Q.toMeasure) :
    ⟪(condExpL2 ℝ ℝ (info_le W) X : Lp ℝ 2 Q.toMeasure),v⟫_ℝ = ⟪X,v⟫_ℝ := by
  let P (x : Lp ℝ 2 Q.toMeasure) : Lp ℝ 2 Q.toMeasure := condExpL2 ℝ ℝ (info_le W) x
  have hm : AEStronglyMeasurable[info W] (P X) Q.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp (condExpL2 ℝ ℝ (info_le W) X).property
  have hp (x : Lp ℝ 2 Q.toMeasure) : ⇑(P x) =ᵐ[Q.toMeasure] Q.toMeasure[⇑x | info W] := by
    have he := (Lp.memLp x).condExpL2_ae_eq_condExp (𝕜 := ℝ) (info_le W)
    rwa [Lp.toLp_coeFn] at he
  have he := h.ae hX hv (Lp.memLp X) (Lp.memLp v)
  calc
    _ = ⟪P X,P v⟫_ℝ := by
      exact (real_inner_comm v (P X)).trans
        ((inner_condExpL2_eq_inner_fun (𝕜 := ℝ) (info_le W) v (P X) hm).symm.trans
          (real_inner_comm (P X) (P v)))
    _ = ⟪X,v⟫_ℝ := by
      rw [L2.inner_def,L2.inner_def]
      simp only [Real.inner_apply]
      exact (integral_congr_ae (((hp X).mul (hp v)).trans he.symm)).trans
        (integral_condExp (info_le W))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
