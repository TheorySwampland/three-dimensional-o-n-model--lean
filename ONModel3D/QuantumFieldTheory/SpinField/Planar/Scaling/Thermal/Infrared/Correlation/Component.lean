module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read

/-! Expand the two real dipoles in the component normalization.
Each magnetic trace contributes a factor one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation

open Critical Filter MeasureTheory
open Critical.Interaction hiding radius
open QFTInfra.Foundation Collision
open FirstZero.Ball (RealWord Separate integrate)
open scoped Topology ComplexConjugate

variable {P : FieldLaw 2} {H A : Dipole} {K : Kernel 2} {M : MomentFamily 2} {Δ : ℝ}
    {n : ℕ} {l : Fin n → Fin 2} {f : Fin n → RealTest}

def block (A : Dipole) := ![A.1,A.2]

def rows (A H : Dipole) : Fin 4 → RealTest := Fin.append (block A) (block H)

def label (i j : Fin 2) : Fin 4 → Fin 2 := Fin.append ![i,i] ![j,j]

def components (P : FieldLaw 2) := P.map (fun ω => Real.sqrt 2 • ω)

def double (A : Dipole) (i : Fin 2) (ω : Field 2) :=
  ω (componentTest i A.1) * ω (componentTest i A.2)

theorem read_sum (A : Dipole) (ω : Field 2) : A.read ω = ∑ i, double A i ω := by
  simp [Dipole.read,magnetic,Fin.sum_univ_two,double]
  rfl

theorem word_two (A : Dipole) (i : Fin 2) (ω : Field 2) :
    (∏ k, ω (componentTest (![i,i] k) (block A k))) = double A i ω := by
  simp [Fin.prod_univ_two,block,double]

theorem word_four (A H : Dipole) (i j : Fin 2) (ω : Field 2) :
    (∏ k, ω (componentTest (label i j k) (rows A H k))) =
      double A i ω * double H j ω := by
  rw [Fin.prod_univ_add (a := 2) (b := 2),label,rows]
  simp only [Fin.append_left,Fin.append_right,word_two]

theorem two_eq (P : FieldLaw 2) (A : Dipole) (i : Fin 2) :
    RealWord (components P) ![i,i] (block A) = 2 * ∫ ω, double A i ω ∂P.toMeasure := by
  rw [RealWord,components,mixedMoment_map_smul,Real.sq_sqrt zero_le_two,mixedMoment]
  simp only [word_two]

theorem four_eq (P : FieldLaw 2) (A H : Dipole) (i j : Fin 2) :
    RealWord (components P) (label i j) (rows A H) =
      4 * ∫ ω, double A i ω * double H j ω ∂P.toMeasure := by
  rw [RealWord,components,mixedMoment_map_smul,show Real.sqrt 2 ^ 4 = 4 by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt zero_le_two]; norm_num,mixedMoment]
  simp only [word_four]

variable (hp : HasProducts P)
include hp

theorem mean_eq (A : Dipole) :
    ∫ ω, A.read ω ∂P.toMeasure =
      (∑ i, RealWord (components P) ![i,i] (block A)) / 2 := by
  have hi (i : Fin 2) : Integrable (double A i) P.toMeasure := by
    have hh := hp 2 (fun k => componentTest (![i,i] k) (block A k))
    simpa only [word_two] using hh
  simp only [read_sum,two_eq,integral_finsetSum _ (fun i _ => hi i),← Finset.mul_sum]
  ring

theorem cross_eq (A H : Dipole) :
    ∫ ω, H.read ω * A.read ω ∂P.toMeasure =
      (∑ i, ∑ j, RealWord (components P) (label i j) (rows A H)) / 4 := by
  have hi (i j : Fin 2) : Integrable (fun ω => double A i ω * double H j ω) P.toMeasure := by
    have hh := hp 4 (fun k => componentTest (label i j k) (rows A H k))
    simpa only [word_four] using hh
  have hh (ω : Field 2) : H.read ω * A.read ω =
      ∑ i, ∑ j, double A i ω * double H j ω := by
    rw [mul_comm,read_sum,read_sum,Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [hh]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp only [integral_finsetSum _ (fun j _ => hi _ j),four_eq]
  simp only [← Finset.mul_sum]
  ring

theorem dipole_eq (A H : Dipole) :
    dipoleCov P H A = (∑ i, ∑ j, RealWord (components P) (label i j) (rows A H))/4 -
      ((∑ i, RealWord (components P) ![i,i] (block A))/2) *
      ((∑ j, RealWord (components P) ![j,j] (block H))/2) := by
  rw [dipoleCov,← (Dipole.product hp H A).2,← Dipole.mean hp,← Dipole.mean hp,
    cross_eq hp,mean_eq hp,mean_eq hp,mul_comm ((_ : ℝ) / 2)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation
end
