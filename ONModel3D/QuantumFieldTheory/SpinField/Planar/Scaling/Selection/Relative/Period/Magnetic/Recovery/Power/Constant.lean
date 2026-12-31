module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Power.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Calibrate

/-! Split a vector jet into its constant term and a multiple of the
jet parameter. This argument uses only the scalar coefficient tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)
open Finset MvPowerSeries

variable {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {n M : ℕ}

def pure (t : Jet ℂ n) (x : X) : Values n X := fun i => component i t • x

theorem evaluate_pure (t : Jet ℂ n) (x : X) (f : X →L[ℝ] ℝ) :
    evaluate (pure t x) f = f x • t := by
  conv_rhs => rhs; rw [← assemble t]
  simp only [evaluate,pure,map_smul,smul_eq_mul,Finset.smul_sum,smul_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

theorem evaluate_add (x y : Values n X) (f : X →L[ℝ] ℝ) :
    evaluate (x+y) f = evaluate x f + evaluate y f := by
  simp only [evaluate,Pi.add_apply,map_add,add_smul,sum_add_distrib]

def Base (v : Values n X) (x : X) : Prop :=
  ∀ f : X →L[ℝ] ℝ, Jet.constant ℂ n (evaluate v f) = (f x : ℂ)

theorem expand_base [Fintype ι] [DecidableEq ι] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} (hz : ∀ i, constantCoeff (F i) = 0)
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    {x : (ι → ℝ) → X} (hx : AnalyticAt ℝ x 0) : Base (expand hn ψ x) (x 0) := by
  intro f
  rw [evaluate_expand hn ψ hx]
  change Jet.constant ℂ n (ψ (UniqueCFT.Rigidity.Arc.QuotientRing.read F M
    (Magnetic.Germ.formal (f ∘ x)))).val = _
  rw [constant_project hz,residue_read,Magnetic.Germ.constant]
  rfl

theorem divide {v : Values n X} {x : X} (h : Base v x) :
    ∃ w, v = pure 1 x + shift (Jet.t ℂ n) w := by
  let C := (((Algebra.ofId ℂ (Jet ℂ n)).comp (Jet.constant ℂ n)).toLinearMap.restrictScalars ℝ)
  have hd (i) : Jet.t ℂ n ∣ basis n i - C (basis n i) := by
    apply Jet.constant_dvd.mp
    rw [map_sub]
    change _ - Jet.constant ℂ n (algebraMap ℂ _ (Jet.constant ℂ n (basis n i))) = 0
    rw [AlgHom.commutes]
    exact sub_self _
  choose d hd using hd
  refine ⟨fun j => ∑ i, component j (d i) • v i,expand_ext fun f => ?_⟩
  rw [evaluate_add,evaluate_pure,evaluate_shift,evaluate_sum,Finset.mul_sum]
  have hh : C (evaluate v f) = f x • (1 : Jet ℂ n) := by
    change algebraMap ℂ (Jet ℂ n) (Jet.constant ℂ n (evaluate v f)) = _
    rw [h,show (f x : ℂ) = algebraMap ℝ ℂ (f x) from rfl,← IsScalarTower.algebraMap_apply,Algebra.algebraMap_eq_smul_one]
  rw [← hh]
  have he : (∑ i, Jet.t ℂ n * f (v i) • d i) = evaluate v f - C (evaluate v f) := by
    simp only [evaluate,map_sum,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by
      rw [mul_smul_comm,← hd,smul_sub,map_smul]
  rw [he,add_comm,sub_add_cancel]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Power
end
