module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Linear.Truncate

/-! Extract the real top coefficient of the differentiated jet as a linear test. It includes the precise factor from ordinary differentiation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Germ (specialize)
open Terminal (Arc readJet readJet_local)
open Selection.Valuation (reduction reduction_zero reduction_surjective dot_reduction)
open Filter
open scoped Classical Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Z : ι → MvPowerSeries ι ℝ} {n m : ℕ}
    {p : MvPowerSeries ι ℝ} {f : (ι → ℝ) → ℝ}

open PowerSeries (coeff)

def last (n : ℕ) : Jet ℂ n →ₗ[ℂ] ℂ where
  toFun x := coeff n (reduction_surjective n x).choose
  map_add' x y := by
    rw [← map_add]
    exact Selection.Linear.same_coeff ((reduction_surjective n _).choose_spec.trans
      (by rw [map_add,(reduction_surjective n x).choose_spec,(reduction_surjective n y).choose_spec]))
      le_rfl
  map_smul' a x := by
    rw [RingHom.id_apply,← map_smul]
    refine Selection.Linear.same_coeff ((reduction_surjective n _).choose_spec.trans ?_) le_rfl
    change _ = readJet n (a • _)
    rw [map_smul]
    exact congrArg (a • ·) (reduction_surjective n x).choose_spec.symm

def top (n : ℕ) : Module.Dual ℝ (Jet ℂ n) :=
  Complex.reLm.comp ((last n).restrictScalars ℝ)

theorem top_reduction (p : PowerSeries ℂ) :
    top n (reduction n p) = (coeff n p).re := by
  have hh : last n (reduction n p) = coeff n p :=
    Selection.Linear.same_coeff (reduction_surjective n (reduction n p)).choose_spec le_rfl
  exact congrArg Complex.re hh

theorem top_dot (p : PowerSeries ℂ) :
    top n (Jet.dot n (reduction (n+1) p)) = ((n+1 : ℕ):ℝ) * (coeff (n+1) p).re := by
  rw [dot_reduction,top_reduction,PowerSeries.coeff_derivative,mul_comm]
  simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
