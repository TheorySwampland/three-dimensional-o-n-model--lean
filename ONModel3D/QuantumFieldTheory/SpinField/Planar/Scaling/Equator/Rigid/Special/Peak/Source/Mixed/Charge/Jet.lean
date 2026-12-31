module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Charge.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Expand the axial special conformal field about an arbitrary center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe

open Filter MeasureTheory Metric
open Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux
local notation "eAxis" => QFTInfra.CFT.axis (d := 2)
local notation "axialJet" => Thermal.Exclusion.Delete.Exterior.Shell.velocity 1
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {X : ℕ → Observable} {m : ℕ}

def angular (i j : Fin 3) (y : Point 2) : Point 2 := y i • eAxis j - y j • eAxis i

theorem angular_continuous (i j : Fin 3) : Continuous (angular i j) :=
  ((continuous_apply i).smul continuous_const).sub ((continuous_apply j).smul continuous_const)

theorem expand_jet (x : Point 2) :
    (fun y : Point 2 => axialJet (y+x)) =
      (fun _ => axialJet x) + (2*x 2) • (id : Point 2 → Point 2) +
        (2*x 0) • angular 2 0 + (2*x 1) • angular 2 1 + axialJet := by
  have he (w : Point 2) : QFTInfra.Foundation.radius w ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
    rw [QFTInfra.Foundation.radius,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_three]
  funext y i
  simp only [Pi.add_apply,Pi.smul_apply,id_eq,angular,
    Thermal.Exclusion.Delete.Exterior.Shell.velocity,inv_one,one_smul,
    Stress.WardFlux.specialField,Pi.sub_apply,smul_eq_mul,he]
  fin_cases i <;> simp [QFTInfra.CFT.axis] <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Probe
end
