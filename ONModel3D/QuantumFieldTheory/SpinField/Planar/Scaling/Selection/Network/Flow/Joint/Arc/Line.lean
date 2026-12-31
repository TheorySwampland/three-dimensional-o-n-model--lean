module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Detect.Ray

/-! All coordinate axes are genuine first-order stationary arcs.
A matrix that fixes their Euler speeds is the identity at the
ordinary law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period
open Measured Selection.Valuation Terminal Branch
open Separated (along speed)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries complexSeries_constant complexSeries_X)
open scoped Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hd : ∀ i j, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (Z i)) = 0)

include hz hd

theorem axis (j : ι) : ∃ ψ : QuotientRing ι Z 1 →ₐ[ℝ] RealJet 1,
    speed ψ = Pi.single j (reduction 1 PowerSeries.X) := by
  let x : ι → ℂ := Pi.single j 1
  let a := (readJet 1).comp (line x)
  have hl : IsLocalHom a := by
    have := readJet_local 1
    have := line_local x
    exact ⟨fun p hp => isUnit_of_map_unit (line x) _ (isUnit_of_map_unit (readJet 1) _ hp)⟩
  have hf (i) : a (complexSeries ι (Z i)) = 0 := by
    refine (reduction_zero 1 _).mpr fun k hk => ?_
    have hz' (i) : MvPowerSeries.constantCoeff (complexSeries ι (Z i)) = 0 := by
      rw [complexSeries_constant,hz,Complex.ofReal_zero]
    have hd' (i j) : MvPowerSeries.constantCoeff
        (MvPowerSeries.pderiv j (complexSeries ι (Z i))) = 0 := by
      rw [complexSeries_pderiv,complexSeries_constant,hd,Complex.ofReal_zero]
    exact Residue.Fixed.two (line_local x) hz' hd' i k (Nat.lt_succ_of_le hk)
  refine ⟨QuotientRing.evaluate Z 1 a le_rfl hl hf,?_⟩
  funext i
  change euler 1 (reduction 1 (line x (complexSeries ι (MvPowerSeries.X i)))) = _
  rw [complexSeries_X,line_X,euler_apply,Selection.Linear.E_apply,PowerSeries.derivative_C_mul_X]
  by_cases he : i = j <;> simp [x,he]

theorem fixed_base {A : Matrix ι ι (Separated.Quotient Z 1)}
    (h : ∀ ψ : QuotientRing ι Z 1 →ₐ[ℝ] RealJet 1,
      (along le_rfl ψ).mapMatrix A *ᵥ speed ψ = speed ψ) :
    A.map (Separated.residue hz) = 1 := by
  ext i j
  obtain ⟨ψ,hψ⟩ := axis hz hd j
  let t := reduction 1 (PowerSeries.X : PowerSeries ℂ)
  have he : (along le_rfl ψ).mapMatrix (A - 1) *ᵥ Pi.single j t = 0 := by
    rw [map_sub,map_one,Matrix.sub_mulVec,Matrix.one_mulVec,← hψ,h,sub_self]
  rw [Matrix.mulVec_single] at he
  have hx : t * along le_rfl ψ ((A-1) i j) = 0 := by
    rw [mul_comm]
    exact congrFun he i
  have hn := Measured.top hx 0 zero_lt_one
  have hc := congrArg (Jet.constant ℂ 0) hn
  rw [Jet.constant_truncate,map_zero] at hc
  have h₀ : Separated.residue hz ((A-1) i j) = 0 := by
    obtain ⟨y,hy⟩ := Separated.project_surjective Z 1 ((A-1) i j)
    rw [← hy,Separated.residue_project]
    rw [← hy] at hc
    apply Complex.ofReal_injective
    rw [← constant_project hz ψ,Complex.ofReal_zero]
    exact hc
  rw [Matrix.sub_apply,map_sub,sub_eq_zero] at h₀
  rw [Matrix.map_apply,h₀,Matrix.one_apply,Matrix.one_apply]
  split <;> simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
