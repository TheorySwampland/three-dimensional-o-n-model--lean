module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Measured.Response
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Branch.Line
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary

/-! The first jets of the coordinate axes determine the constant
insertion matrix. Each axis survives because the force has zero constant
and linear terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Module Reference Letter.Period
open MvPowerSeries Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries complexSeries_constant)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (evaluate residue_read)
open scoped Classical

private theorem parameter_coeff (p : PowerSeries ℂ) :
    PowerSeries.coeff 1 (p * PowerSeries.X) = PowerSeries.constantCoeff p := by
  simpa only [pow_one,zero_add,PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    PowerSeries.coeff_mul_X_pow p 1 0

private theorem parameter_mul (u : Jet ℂ 1) :
    u * reduction 1 PowerSeries.X =
      reduction 1 (PowerSeries.C (Jet.constant ℂ 1 u) * PowerSeries.X) := by
  obtain ⟨p,rfl⟩ := reduction_surjective 1 u
  rw [constant_reduction,← map_mul,← sub_eq_zero,← map_sub,reduction_zero]
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl
  · simp only [map_sub,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,
      PowerSeries.constantCoeff_X,mul_zero,sub_self]
  · simp only [map_sub,parameter_coeff,PowerSeries.constantCoeff_C,sub_self]

private theorem parameter_injective :
    Function.Injective (fun c : ℂ => reduction 1 (PowerSeries.C c * PowerSeries.X)) := by
  intro c d h
  change reduction 1 (PowerSeries.C c * PowerSeries.X) =
    reduction 1 (PowerSeries.C d * PowerSeries.X) at h
  have hz : reduction 1 (PowerSeries.C c * PowerSeries.X - PowerSeries.C d * PowerSeries.X) = 0 := by
    rw [map_sub,h,sub_self]
  have he := (reduction_zero _ _).mp hz 1 le_rfl
  simpa only [map_sub,parameter_coeff,PowerSeries.constantCoeff_C,sub_eq_zero] using he

private theorem line_force {ι : Type} [Fintype ι] (w : ι → ℂ)
    {p : MvPowerSeries ι ℝ} (h₀ : constantCoeff p = 0)
    (h₁ : ∀ j, constantCoeff (pderiv j p) = 0) :
    reduction 1 (Branch.line w (complexSeries ι p)) = 0 := by
  rw [reduction_zero]
  intro k hk
  have h : k = 0 ∨ k = 1 := by omega
  have hl := Branch.line_local w
  rcases h with rfl | rfl
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,Residue.Fixed.constant hl,
      complexSeries_constant,h₀,Complex.ofReal_zero]
  have hd := congrArg (fun z : PowerSeries ℂ => PowerSeries.coeff 0 z)
    (derivative_arc (Branch.line w) hl (complexSeries ι p))
  simp only [PowerSeries.coeff_derivative,Nat.cast_zero,zero_add,mul_one] at hd
  rw [hd,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_mul,Residue.Fixed.constant hl,complexSeries_pderiv,complexSeries_constant,h₁,
    Complex.ofReal_zero,zero_mul]

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
  {K : Channel c A} {b : Basis ι ℝ E} {P : Letter.Pattern A → MvPowerSeries ι ℝ}
  {q : Letters A} {G P₀ : ι → MvPowerSeries ι ℝ}

theorem origin (a : StationaryCoordinates K b P q G) (B : Matrix ι ι (MvPowerSeries ι ℝ))
    (h : ∀ M n (hn : n ≤ M) (ψ : QuotientRing ι a.drift M →ₐ[ℝ] RealJet n) i,
      Measured.euler n (a.arcRead ψ (P₀ i)) =
        ∑ j, a.arcVelocity hn ψ j * a.arcRead ψ (B i j))
    (hx : ∀ i, subst a.inverse (P₀ i) = X i) :
    B.map constantCoeff = 1 := by
  ext i j
  let w : ι → ℂ := Pi.single j 1
  let φ := (readJet 1).comp (Branch.line w)
  have hloc : IsLocalHom φ := by
    let := Branch.line_local w
    let := readJet_local 1
    exact ⟨fun p hp => isUnit_of_map_unit (Branch.line w) p (isUnit_of_map_unit (readJet 1) _ hp)⟩
  have hkill (k : ι) : φ (complexSeries ι (a.drift k)) = 0 :=
    line_force w (a.experiment.zero k) (a.experiment.flat k)
  let hn : (1 : ℕ) ≤ 1 := le_rfl
  let ψ := evaluate a.drift 1 φ hn hloc hkill
  let τ : Jet ℂ 1 := reduction 1 PowerSeries.X
  have hspeed (k : ι) : Separated.speed ψ k = if k = j then τ else 0 := by
    change Measured.euler 1 (Letter.Period.position ψ k) = _
    have hpos : Letter.Period.position ψ k = reduction 1 (Branch.line w (X k)) :=
      Measured.evaluated_X hn (Branch.line w) hloc hkill k
    rw [hpos,Branch.line_X,Measured.euler_apply,Linear.E_apply,PowerSeries.derivative_C_mul_X,mul_comm]
    by_cases hk : k = j
    · subst k
      simp [w,τ]
    · simp [w,hk]
  let T := (Separated.along hn ψ).mapMatrix (a.marker 1)
  have hres (u : Separated.Quotient a.drift 1) :
      Jet.constant ℂ 1 (Separated.along hn ψ u) =
        (Separated.residue a.experiment.zero u : ℂ) := by
    obtain ⟨v,rfl⟩ := Separated.project_surjective a.drift 1 u
    change Jet.constant ℂ 1 (Separated.evaluate hn ψ (Separated.project a.drift 1 v)).val = _
    rw [Separated.evaluate_project,constant_project a.experiment.zero,Separated.residue_project]
  have hT (k l : ι) : Jet.constant ℂ 1 (T k l) = if k = l then 1 else 0 := by
    change Jet.constant ℂ 1 (Separated.along hn ψ (a.marker 1 k l)) = _
    have he := congrArg (fun C : Matrix ι ι ℝ => C k l) (a.marker_normal 1)
    change Separated.residue a.experiment.zero (a.marker 1 k l) = (1 : Matrix ι ι ℝ) k l at he
    rw [hres,he,Matrix.one_apply]
    split <;> simp
  have hv (k : ι) : a.arcVelocity hn ψ k = if k = j then τ else 0 := by
    change T.mulVec (Separated.speed ψ) k = _
    simp only [Matrix.mulVec,dotProduct,hspeed,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    change T k j * reduction 1 PowerSeries.X = _
    rw [parameter_mul,hT]
    split <;> simp [τ]
  have hP : Measured.euler 1 (a.arcRead ψ (P₀ i)) = if i = j then τ else 0 := by
    rw [a.arcRead_apply,StationaryCoordinates.eval,atRoot_apply a.centered,hx]
    exact hspeed i
  have hb : Jet.constant ℂ 1 (a.arcRead ψ (B i j)) = ((constantCoeff (B i j) : ℝ) : ℂ) := by
    rw [a.arcRead_apply,constant_project a.experiment.zero,StationaryCoordinates.eval,
      atRoot_apply a.centered,residue_read,Letter.Period.subst_constant a.centered]
  have he := h 1 1 hn ψ i
  rw [hP] at he
  simp only [hv,ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at he
  have hf : reduction 1 (PowerSeries.C ((constantCoeff (B i j) : ℝ) : ℂ) * PowerSeries.X) =
      if i = j then τ else 0 := by
    rw [← hb,← parameter_mul,mul_comm]
    exact he.symm
  rw [Matrix.map_apply,Matrix.one_apply]
  apply Complex.ofReal_injective
  apply parameter_injective
  dsimp only
  rw [hf]
  split <;> simp [τ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
