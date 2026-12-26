module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Unit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump

/-! Shrinking two real windows identifies the separated kernel.
The square of the change of field unit exactly cancels the factor
between the magnetic covariance and a single real component. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball

open Critical Critical.Interaction Collision Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open Collision.Split (bump bump_at bump_concentrates)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

private theorem pair_limit (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    {c : Spacing} (hc : c.val ^ 2 = 2) (i j : Fin 2) {x y : Point 2} (hxy : x ≠ y) :
    Tendsto (fun n => RealWord (Orbit.change c μ) ![i,j] ![bump x n,bump y n]) atTop
      (𝓝 (if i = j then powerKernel Δ x y else 0)) := by
  have hx := bump_concentrates x
  have hy := bump_concentrates y
  have he (n : ℕ) := unit_pair h hc i j (hx.window n) (hy.window n)
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    have ht := (Complex.continuous_re.tendsto _).comp
      (pair_tendsto_of_concentrates hu hxy hx hy)
    rw [Complex.ofReal_re] at ht
    exact ht.congr fun n => ((he n).trans (ite_eq_left hij)).symm
  rw [ite_eq_right hij]
  exact tendsto_const_nhds.congr fun n => ((he n).trans (ite_eq_right hij)).symm

theorem unit (h : Input ν S z μ Δ) (hu : UnitCovariance μ Δ)
    {c : Spacing} (hc : c.val ^ 2 = 2) (hr : Reconstructs (Orbit.change c μ) M W)
    (hk : RepresentsSeparated M K) : UnitTwoPoint K Δ := by
  intro i j x y hxy
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  refine tendsto_nhds_unique (word_limit hr.1 hk ![i,j] hi
    (F := fun n => ![bump x n,bump y n]) Rotation.radius_tendsto ?_)
    (pair_limit h hu hc i j hxy)
  intro n k
  fin_cases k <;> exact bump_at _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Ball
