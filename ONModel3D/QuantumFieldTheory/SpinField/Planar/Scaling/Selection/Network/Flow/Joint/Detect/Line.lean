module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Extension.Bidegree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Fixed.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Marker

/-! Flatness of the measured force allows every line to be used at
order one. Its first coefficient is the linear combination of the
one-letter observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Terminal Branch PowerSeries
open UniqueCFT.Rigidity.Arc (complexSeries complexSeries_constant)

variable {ι α : Type} [Fintype ι] {F : ι → MvPowerSeries ι ℝ} {T : Observation ι α}
    {z : α} {p : MvPowerSeries ι ℝ}

theorem first (h : Extension.Agrees (fun i => complexSeries ι (F i)) T z (complexSeries ι p))
    (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)
    (x : ι → ℂ) :
    coeff 1 (line x (complexSeries ι p)) = ∑ i, T.seed (T.shift z i) * x i := by
  have hz' (i) : MvPowerSeries.constantCoeff (complexSeries ι (F i)) = 0 := by
    rw [complexSeries_constant,hz,Complex.ofReal_zero]
  have hd' (i j) : MvPowerSeries.constantCoeff
      (MvPowerSeries.pderiv j (complexSeries ι (F i))) = 0 := by
    rw [complexSeries_pderiv,complexSeries_constant,hd,Complex.ofReal_zero]
  have hl := line_local x
  rw [← h _ hl 1 (fun i k hk => Residue.Fixed.two hl hz' hd' i k (Nat.lt_succ_of_le hk))]
  have he := congrArg (coeff 0) ((T.controlled (line x)).2 z)
  simpa only [coeff_derivative,zero_add,Nat.cast_zero,mul_one,line_X,derivative_C_mul_X,
    coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C,(T.controlled (line x)).1]
    using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
