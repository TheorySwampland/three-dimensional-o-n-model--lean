module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Tangent

/-! Differentiate the law and the posterior in the original formal
variables before projecting. These product rules keep the derivatives
of the law, kernel, and variable test separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference.Action Reference.Action.Series Module MvPowerSeries

variable {ι : Type} {E F : Type*} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

omit [DecidableEq ι] in
theorem seriesPartial_add (j : ι) (x y : Series ι E) :
    seriesPartial j (x+y) = seriesPartial j x + seriesPartial j y := by
  apply Series.ext
  intro d
  simp only [seriesPartial,term_ofFn,map_add,smul_add]

theorem seriesPartial_smul (j : ι) (p : MvPowerSeries ι ℝ) (x : Series ι E) :
    seriesPartial j (p • x) = pderiv j p • x + p • seriesPartial j x := by
  apply detected
  intro L
  simp only [evaluate_partial,map_add,evaluate_smul,Derivation.leibniz,smul_eq_mul]
  rw [add_comm,mul_comm (evaluate L x) (pderiv j p)]

theorem seriesPartial_embed (j : ι) (x : E) :
    seriesPartial j (embed x : Series ι E) = 0 := by
  apply Series.ext
  intro d
  rw [seriesPartial,term_ofFn,term_embed,ite_eq_right,map_zero,smul_zero]
  intro h
  have hj := congrArg (fun b : ι →₀ ℕ => b j) h
  simp at hj

def partialTransfer (j : ι) (T : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F) :
    Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F where
  toFun x := seriesPartial j (T x) - T (seriesPartial j x)
  map_add' x y := by simp only [map_add,seriesPartial_add,add_sub_add_comm]
  map_smul' p x := by
    simp only [map_smul,RingHom.id_apply,seriesPartial_smul,map_add,smul_sub,add_sub_add_left_eq_sub]

theorem partialTransfer_apply (j : ι) (T : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F)
    (x : Series ι E) :
    seriesPartial j (T x) = partialTransfer j T x + T (seriesPartial j x) :=
  (sub_add_cancel _ _).symm

theorem partialTransfer_embed (j : ι) (T : Series ι E →ₗ[MvPowerSeries ι ℝ] Series ι F)
    (x : E) : partialTransfer j T (embed x) = seriesPartial j (T (embed x)) := by
  change seriesPartial j (T (embed x)) - T (seriesPartial j (embed x)) = _
  rw [seriesPartial_embed,map_zero,sub_zero]

variable [Fintype ι]

theorem reading_partial (j : ι) (D : Series ι (Dual ℝ E)) (x : Series ι E) :
    pderiv j (Center.reading D x) =
      Center.reading (seriesPartial j D) x + Center.reading D (seriesPartial j x) := by
  let B : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ :=
    { toFun := fun y => pderiv j (Center.reading D y) - Center.reading D (seriesPartial j y)
      map_add' := by intro u v; simp only [map_add,seriesPartial_add,add_sub_add_comm]
      map_smul' := by
        intro p u
        simp only [map_smul,RingHom.id_apply,seriesPartial_smul,map_add,Derivation.leibniz,
          smul_eq_mul,mul_sub]
        rw [mul_comm (Center.reading D u) (pderiv j p),
          add_comm (p * pderiv j (Center.reading D u)),add_sub_add_left_eq_sub] }
  have h : B = Center.reading (seriesPartial j D) := by
    apply scalar_ext
    intro f
    change pderiv j (Center.reading D (embed f)) -
      Center.reading D (seriesPartial j (embed f)) = Center.reading (seriesPartial j D) (embed f)
    rw [seriesPartial_embed,map_zero,sub_zero,Center.reading_embed,Center.reading_embed,evaluate_partial]
  exact sub_eq_iff_eq_add.mp (DFunLike.congr_fun h x)

theorem reading_partial_constant (j : ι) (D : Series ι (Dual ℝ E)) (e : E)
    (h : Center.reading D (embed e) = 1) :
    Center.reading (seriesPartial j D) (embed e) = 0 := by
  have he := reading_partial j D (embed e)
  have hz : pderiv j (1 : MvPowerSeries ι ℝ) = 0 := by
    simpa only [map_one] using
      (pderiv j : Derivation ℝ (MvPowerSeries ι ℝ) (MvPowerSeries ι ℝ)).map_algebraMap (1 : ℝ)
  rw [seriesPartial_embed,map_zero,add_zero,h,hz] at he
  exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
