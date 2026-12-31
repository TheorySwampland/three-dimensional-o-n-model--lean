module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Line
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action

/-! Every first-order line factors through the separated stationary
quotient. Equality to the zero-direction evaluation says exactly
that the linear coefficient vanishes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect

open Branch Terminal PowerSeries Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet realForm QuotientRing complexSeries complexSeries_constant)
open Letter.Period

variable {ι : Type} [Fintype ι] (x : ι → ℂ)
    {F : ι → MvPowerSeries ι ℝ} (hz : ∀ i, MvPowerSeries.constantCoeff (F i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (F i)) = 0)

def ray : MvPowerSeries ι ℝ →ₐ[ℝ] Jet ℂ 1 :=
  QuotientRing.restricted ((readJet 1).comp (line x))

include hz hd in
theorem factor :
    ∃ φ : Separated.Quotient F 1 →ₐ[ℝ] Jet ℂ 1,
      ∀ p, φ (Separated.project F 1 (QuotientRing.read F 1 p)) = ray x p := by
  let a := (readJet 1).comp (line x)
  have hl : IsLocalHom a := by
    have := readJet_local 1
    have := line_local x
    exact ⟨fun p hp => isUnit_of_map_unit (line x) _ (isUnit_of_map_unit (readJet 1) _ hp)⟩
  have hf (i) : a (complexSeries ι (F i)) = 0 := by
    refine (reduction_zero 1 _).mpr fun k hk => ?_
    have hz' (i) : MvPowerSeries.constantCoeff (complexSeries ι (F i)) = 0 := by
      rw [complexSeries_constant,hz,Complex.ofReal_zero]
    have hd' (i j) : MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv j (complexSeries ι (F i))) = 0 := by
      rw [complexSeries_pderiv,complexSeries_constant,hd,Complex.ofReal_zero]
    exact Residue.Fixed.two (line_local x) hz' hd' i k (Nat.lt_succ_of_le hk)
  exact ⟨(realForm 1).val.comp (Separated.evaluate le_rfl
    (QuotientRing.evaluate F 1 a le_rfl hl hf)),fun _ => rfl⟩

theorem zero_line (p : MvPowerSeries ι ℂ) : coeff 1 (line 0 p) = 0 := by
  have h := congrArg (coeff 0) (derivative_arc (line 0) (line_local _) p)
  simpa only [line_X,Pi.zero_apply,map_zero,zero_mul,mul_zero,Finset.sum_const_zero,
    coeff_derivative,zero_add,Nat.cast_zero,mul_one] using h

theorem ray_eq (p : MvPowerSeries ι ℝ) :
    ray x p = ray 0 p ↔ coeff 1 (line x (complexSeries ι p)) = 0 := by
  change reduction 1 (line x (complexSeries ι p)) = reduction 1 (line 0 (complexSeries ι p)) ↔ _
  rw [← sub_eq_zero,← map_sub,reduction_zero]
  constructor
  · intro h
    simpa only [map_sub,zero_line,sub_zero] using h 1 le_rfl
  intro h k hk
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [map_sub,coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,
      Residue.Fixed.constant (line_local _),Residue.Fixed.constant (line_local _),sub_self]
  rw [map_sub,h,zero_line,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect
end
