module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Limit.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Position

/-! Treat the magnetic and second harmonic pairs on their common sequence. Both denominators are the axial correlations, so the values at unit separation are exactly one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair

open Filter MeasureTheory QFTInfra.Foundation Threshold Qualification
open Spatial
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Point 2}
  {x y : α → Site} {η t : ℝ} {r R : ℕ}

inductive Mode
  | magnetic | double
  deriving DecidableEq, Fintype

def labels : Mode → Fin 2 → Label
  | .magnetic => ![.plus,.minus]
  | .double => ![.doublePlus,.doubleMinus]

def lattice (ν : ProbabilityMeasure (SpinConfiguration 2)) : Mode → Site → ℝ
  | .magnetic => twoPoint ν
  | .double => Charge.kernel ν

def reference (ν : ProbabilityMeasure (SpinConfiguration 2)) (b : Mode) (R : ℕ) :=
  lattice ν b (Pi.single 0 (R:ℤ))

def profile (ν : ProbabilityMeasure (SpinConfiguration 2)) (f : Filter α)
    (v : α → ℕ) (b : Mode) (X : Point 2) :=
  Limit.value ν f v (labels b) ![X,0]

theorem positive (hν : IsFreeBoundaryState betaChi ν) (b : Mode) (x : Site) :
    0 < lattice ν b x := by
  cases b
  · exact twoPoint_pos hν x
  exact Qualification.kernel_pos hν x

theorem ref_pos (hν : IsFreeBoundaryState betaChi ν) (b : Mode) (r : ℕ) :
    0 < reference ν b r := positive hν b _

theorem antitone (hν : IsFreeBoundaryState betaChi ν) (b : Mode) :
    Antitone (reference ν b) := by
  cases b
  · exact axial_antitone hν
  exact Charge.axial_antitone hν

theorem midpoint (hν : IsFreeBoundaryState betaChi ν) (b : Mode) (r m : ℕ) :
    reference ν b (r+m)^2 ≤ reference ν b r * reference ν b (r+2*m) := by
  cases b
  · exact axial_logConvex hν r m
  exact Charge.axial_logConvex hν r m

theorem below (hν : IsFreeBoundaryState betaChi ν) (b : Mode) {x : Site}
    (h : (∑ i, (x i).natAbs) ≤ r) : reference ν b r ≤ lattice ν b x := by
  cases b
  · exact Charge.twoPoint_axis_le hν h
  exact Charge.kernel_axis_le hν h

theorem norm_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (b : Mode) :
    norm ν R (labels b) = reference ν b R := by
  unfold norm scale
  rw [Fin.prod_univ_two]
  cases b
  · exact Real.mul_self_sqrt (axial_pos hν R).le
  exact Real.mul_self_sqrt (Charge.axial_nonneg hν R)

theorem kernel_eq (hν : IsFreeBoundaryState betaChi ν) (R : ℕ) (b : Mode) (x y : Site) :
    kernel ν R (labels b) ![x,y] = lattice ν b (x-y) / reference ν b R := by
  rw [kernel,norm_eq hν,Harmonic.value,product,Fin.prod_univ_two]
  cases b
  · change Dipole.corr ν (StatisticalMechanics.PhaseDiagram.XY.evaluation x *
        (StatisticalMechanics.PhaseDiagram.XY.evaluation y)⁻¹) / _ = twoPoint ν (x-y) / _
    rw [← div_eq_mul_inv,Dipole.corr_dipole hν]
  change Dipole.corr ν ((StatisticalMechanics.PhaseDiagram.XY.evaluation x)^2 *
      ((StatisticalMechanics.PhaseDiagram.XY.evaluation y)^2)⁻¹) / _ = Charge.kernel ν (x-y) / _
  rw [← div_eq_mul_inv,← div_pow,← Charge.integral_kernel hν x y]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair
end
