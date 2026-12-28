module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Homogeneous.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Shell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Similarity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-! Inversion and homogeneity at every cluster with a positive
axial value. The summable shell readings alone imply the strict
subvolume exponent needed to propagate positivity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian ConformalFieldTheory
open Reflect (sites_lattice index)
open Thermal.Crossing (Homogeneous summable_line)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {n : ℕ} {Δ : ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hu : 0 < line Q 1) (h : Sparse.Comparison ν)

include hν hS hp hQ hu

theorem subvolume (hh : Homogeneous Q Δ) : Δ < 3/2 := by
  by_contra! he
  obtain ⟨j, hj⟩ := ((summable_line hν hS hp hQ).tendsto_atTop_zero.eventually_lt_const hu).exists
  let t := ((16:ℝ)^j)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hle : t ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hw : t ^ (-(3:ℝ)) ≤ t ^ (-2*Δ) :=
    Real.rpow_le_rpow_of_exponent_ge ht hle (by linarith only [he])
  have hv : t^3 * (t ^ (-(3:ℝ)) * line Q 1) = line Q 1 := by
    rw [Real.rpow_neg ht.le, show t ^ (3:ℝ) = t^3 by norm_num,
      mul_inv_cancel_left₀ (pow_ne_zero _ ht.ne')]
  change t^3 * line Q t < line Q 1 at hj
  rw [hh.axis ht] at hj
  exact hj.not_ge (hv.ge.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw hu.le) (pow_pos ht 3).le))

include h

theorem inversion (hn : Even n) : Fuse.Inverts (normalizedKernel Q) (index Q) n := by
  have hs := samples hν hS hp hu hQ
  have hk := normalized_analytic hν hS hp hQ
  refine Fuse.inverts_of_sparse (hs.bounded hν) hk (normalized_singular hν hS hp hQ hu) ?_ hn
  obtain ⟨_, _, ha⟩ := hs
  exact h.mono fun _ hw => Fuse.inverts hν (sites_lattice ν) ha hk
    (local_inversion hν (samples hν hS hp hu hQ) hk hw)

theorem tested (hn : Even n) (l : Fin n → Fin 2) : Ward.Tested Q (index Q) l := by
  obtain ⟨_, _, ha⟩ := samples hν hS hp hu hQ
  have hi := inversion hν hS hp hQ hu h hn
  exact ((hi.local hν (sites_lattice ν) ha l).unscale hu).tested hν hS hp hQ

theorem homogeneous : Homogeneous Q (index Q) := by
  obtain ⟨_, _, hr, hk, ha⟩ := Magnetic.reconstructs hν hS hp hQ
  intro k l x hx r
  rcases Nat.even_or_odd k with he | ho
  · exact Projection.homogeneous hr hk ha l ((tested hν hS hp hQ hu h he l).germ hr.1 hk)
      hx r.property
  have hz := Stress.Color.kernel_odd (cluster_orthogonal hν hS hQ) hr.1 hk l ho
  have hi : Function.Injective (r.val • x) :=
    fun _ _ e => hx (smul_right_injective _ r.property.ne' e)
  rw [hz _ hi, hz x hx, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
