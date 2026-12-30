module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Realization
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The reflected pair of a monomial is the magnetic kernel on two
disjoint lists, with the axial normalization in each slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open QFTInfra.OsterwalderSchraderAxiom renaming timeReflection → reverseTime
open Selection.Network.Eliminate.Origin.Cap.Traction (mirror)
open scoped Matrix
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)

/-- The component unit for an entire word. -/
def factor (Q : FieldLaw 2) (m : ℕ) := Real.sqrt (line Q 1) ^ m

theorem factor_pos (m : ℕ) : 0 < factor g.Q m := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  exact pow_pos (Real.sqrt_pos.mpr (hg.unit hν g.raw g.probe g.cluster)) m

variable {m : ℕ} {z : Fin m → Location} {a ρ : ℝ}

/-- Coordinates of the insertions after translating the table into the future. -/
def raised (a : ℝ) (z : Fin m → Location) (i : Fin m) : Location :=
  z i + a • QFTInfra.CFT.axis 0

theorem raised_injective (hz : Function.Injective z) (a : ℝ) :
    Function.Injective (raised a z) :=
  fun _ _ he => hz (add_right_cancel he)

theorem raised_positive (hv : ∀ i, z i ∈ ball 0 ρ) (ha : ρ < a) (i : Fin m) :
    0 < raised a z i 0 := by
  have h : |z i 0| < ρ := (norm_le_pi_norm (z i) 0).trans_lt (mem_ball_zero_iff.mp (hv i))
  simp only [raised, Pi.add_apply, Pi.smul_apply, QFTInfra.CFT.axis, Pi.single_eq_same,
    smul_eq_mul, mul_one]
  linarith only [(abs_lt.mp h).1, ha]

theorem reverse_eq : reverseTime 2 = mirror.mulVec := by
  funext x i
  rw [mirror, Matrix.mulVec_diagonal]
  fin_cases i <;> simp [reverseTime]

theorem placed_monic (l : Fin m → Fin 2) (z : Fin m → Location) (a : ℝ) :
    placed a (monic l z) = monic l (raised a z) := by
  rw [placed, Table.place, push_monic, Finset.prod_const_one, one_smul]
  rfl

theorem reflected_monic (l : Fin m → Fin 2) (z : Fin m → Location) :
    reflected (monic l z) = monic l (reverseTime 2 ∘ z) := by
  rw [reflected, push_monic, Finset.prod_const_one, one_smul, reverse_eq]

theorem doubled_injective (hz : Function.Injective z) (hp : ∀ i, 0 < z i 0) :
    Function.Injective (Fin.append (reverseTime 2 ∘ z) z) := by
  refine Fin.append_injective_iff.mpr ⟨Radial.Element.reverse_injective.comp hz, hz, ?_⟩
  intro i j he
  have h := congrFun he 0
  simp only [Function.comp_apply, reverseTime, ite_true] at h
  exact (lt_trans (neg_lt_zero.mpr (hp i)) (hp j)).ne h

theorem joint_monic (l : Fin m → Fin 2) (hz : Function.Injective z)
    (hv : ∀ i, z i ∈ ball 0 ρ) (ha : ρ < a) :
    Magnetic.kernel g.Q (m+m) (Fin.append l l)
        (Fin.append (reverseTime 2 ∘ raised a z) (raised a z)) =
      factor g.Q m ^ 2 * pairing g.Q a (monic l z) := by
  have hi := doubled_injective (raised_injective hz a) (raised_positive hv ha)
  rw [pairing, placed_monic, reflected_monic, ← monic_append,
    value_monic (Radial.Element.kernel_symmetric g) _ hi]
  have h := (factor_pos g m).ne'
  erw [normalizedKernel, inv_pow, pow_add, ← sq, mul_inv_cancel_left₀ (pow_ne_zero 2 h)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
