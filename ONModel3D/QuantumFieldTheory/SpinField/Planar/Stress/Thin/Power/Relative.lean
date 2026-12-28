module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Relative

/-! # Relative angles at a common vertex -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power


open MeasureTheory StatisticalMechanics PhaseDiagram XY NonGaussian

variable {I E : Type}

open Susceptibility.Average.Rotor (relative integral_relative)

def read : Option I → Charge I
  | none => 1
  | some i => evaluation i

def edge (g : Bridge.Graph (Option I) E) (e : E) : Charge I :=
  read (g.left e) / read (g.right e)

private theorem reindex_read (z : Option I → Circle) (i : Option I) :
    read i (relative I z) = z i / z none := by
  cases i
  · exact (div_self' _).symm
  · rfl

private theorem relative_edge (z : Option I → Circle) (a b : Option I) :
    (evaluation a / evaluation b) z = (read a / read b) (relative I z) := by
  change z a / z b = read a (relative I z) / read b (relative I z)
  rw [reindex_read,reindex_read,div_div_div_cancel_right]

variable [Fintype I] [Fintype E]

/-- First harmonic of a graph, retaining a named vertex at each end. -/
def moment (g : Bridge.Graph I E) (i j : I) : ℝ :=
  XY.fourier g.charge g.coupling (evaluation i / evaluation j)

theorem moment_relative (g : Bridge.Graph (Option I) E) (a b : Option I) :
    moment g a b = XY.fourier (edge g) g.coupling (read a / read b) := by
  have he (z : Option I → Circle) (e : E) : g.charge e z = edge g e (relative I z) :=
    relative_edge z _ _
  have hw (z : Option I → Circle) : angleWeight g.charge g.coupling 1 z =
      angleWeight (edge g) g.coupling 1 (relative I z) := by
    simp only [angleWeight,he]
  have hc := continuous_angleWeight (edge g) g.coupling 1
  let p := read a / read b
  have hp := (continuous_re.comp (map_continuous p)).mul hc
  unfold moment XY.fourier coefficient partition
  simp only [relative_edge,hw]
  exact congrArg₂ (· / ·) (integral_relative hp) (integral_relative hc)

theorem moment_nonneg (g : Bridge.Graph I E) (a b : I) : 0 ≤ moment g a b :=
  fourier_nonneg _ g.nonneg _

theorem moment_comm (g : Bridge.Graph I E) (a b : I) : moment g a b = moment g b a := by
  unfold moment XY.fourier coefficient
  congr 1
  refine integral_congr_ae (.of_forall fun z => ?_)
  change re (z a / z b) * _ = re (z b / z a) * _
  rw [real_div,real_div,mul_comm (re _),mul_comm (im _)]
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Power
end
