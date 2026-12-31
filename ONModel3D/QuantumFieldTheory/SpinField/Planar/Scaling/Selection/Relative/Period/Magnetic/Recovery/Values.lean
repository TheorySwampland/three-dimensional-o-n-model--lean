module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Action

/-! Expand a vector-valued analytic germ in a fixed real basis of
the finite complex jet. Every real linear probe reads its prescribed
scalar jet, including when the target is a space of normal measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing realForm)
open MvPowerSeries Module Finset
open Magnetic.Germ (sample sample_linear)
open scoped Classical

abbrev Index (n : ℕ) := Fin (Module.finrank ℝ (Jet ℂ n))
abbrev Values (n : ℕ) (X : Type) := Index n → X

def basis (n : ℕ) : Basis (Index n) ℝ (Jet ℂ n) := Module.finBasis ℝ (Jet ℂ n)

variable {n M : ℕ} {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def component (i : Index n) : Dual ℝ (Jet ℂ n) := (basis n).coord i

theorem assemble (v : Jet ℂ n) : ∑ i, component i v • basis n i = v :=
  (basis n).sum_repr v

def test (v : Values n X) (L : Dual ℝ (Jet ℂ n)) : X :=
  ∑ i, L (basis n i) • v i

def testMap (L : Dual ℝ (Jet ℂ n)) : Values n X →L[ℝ] X :=
  ∑ i, L (basis n i) • ContinuousLinearMap.proj i

theorem testMap_apply (L : Dual ℝ (Jet ℂ n)) (v : Values n X) :
    testMap L v = test v L := by
  simp only [testMap,test,_root_.sum_apply,_root_.smul_apply,ContinuousLinearMap.proj_apply]

def evaluate (v : Values n X) (f : X →L[ℝ] ℝ) : Jet ℂ n :=
  ∑ i, f (v i) • basis n i

theorem evaluate_test (v : Values n X) (L : Dual ℝ (Jet ℂ n)) (f : X →L[ℝ] ℝ) :
    L (evaluate v f) = f (test v L) := by
  simp only [evaluate,test,map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable [Fintype ι] [DecidableEq ι] [CompleteSpace X]
    {F : ι → MvPowerSeries ι ℝ} (hn : n ≤ M)
    (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n) {x : (ι → ℝ) → X}

def expand (x : (ι → ℝ) → X) : Values n X := fun i =>
  if h : AnalyticAt ℝ x 0 then
    (sample_linear F M h ((component i).comp
      (((realForm n).val.comp (Separated.evaluate hn ψ)).toLinearMap))).choose
  else 0

theorem expand_apply (hx : AnalyticAt ℝ x 0) (i : Index n) (f : X →L[ℝ] ℝ) :
    f (expand hn ψ x i) = component i (Separated.along hn ψ (sample F M (f ∘ x))) := by
  rw [expand,dite_eq_left hx]
  exact ((sample_linear F M hx _).choose_spec f).symm

theorem evaluate_expand (hx : AnalyticAt ℝ x 0) (f : X →L[ℝ] ℝ) :
    evaluate (expand hn ψ x) f = Separated.along hn ψ (sample F M (f ∘ x)) := by
  simp only [evaluate,expand_apply hn ψ hx]
  exact assemble _

theorem test_expand (hx : AnalyticAt ℝ x 0) (L : Dual ℝ (Jet ℂ n)) (f : X →L[ℝ] ℝ) :
    f (test (expand hn ψ x) L) = L (Separated.along hn ψ (sample F M (f ∘ x))) := by
  rw [← evaluate_test,evaluate_expand hn ψ hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery
end
