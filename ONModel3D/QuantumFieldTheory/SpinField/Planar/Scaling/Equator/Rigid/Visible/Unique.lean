module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Parity

/-! Select a unique law after normalizing only the separated pair.
The subvolume scaling excludes a contact ambiguity in the probe
variance, which then fixes the absolute amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible

open Critical Critical.Interaction Collision Filter NonGaussian QFTInfra.Foundation
open Reflect (index)
open Sparse (Agree)
open Selection.Observation (variance)
open Selection.Separate (read)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {P Q : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : Sparse.Comparison ν) (hP : P ∈ clusterLaws ν S p) (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp h hQ

theorem normalized_variance : variance (normalizedLaw Q) p = (line Q 1)⁻¹ := by
  have hu := unit hν hS hp h hQ
  simp only [variance, FirstZero.Ball.RealWord, mixedMoment, Fin.prod_const]
  erw [normalizedLaw, second_map_smul, (cluster_unit hν hS hp hQ).2,
    mul_one, inv_pow, Real.sq_sqrt hu.le]

include hP

theorem index_eq : index P = index Q := by
  have hr := ratio hν hS hp h hP hQ (unit hν hS hp h hP) (unit hν hS hp h hQ)
  rw [index, index, ← inv_div (line P 2), hr, inv_div]

theorem kernel (n : ℕ) : Agree (normalizedKernel P) (normalizedKernel Q) n := by
  rcases Nat.even_or_odd n with he | ho
  · obtain ⟨m, rfl⟩ := he
    exact even hν hS hp hP hQ (unit hν hS hp h hP) (unit hν hS hp h hQ) h m
  obtain ⟨_, _, hr, hk, _⟩ := Magnetic.reconstructs hν hS hp hP
  obtain ⟨_, _, ht, hl, _⟩ := Magnetic.reconstructs hν hS hp hQ
  intro l x hx
  erw [normalizedKernel, normalizedKernel,
    Stress.Color.kernel_odd (cluster_orthogonal hν hS hP) hr.1 hk l ho x hx,
    Stress.Color.kernel_odd (cluster_orthogonal hν hS hQ) ht.1 hl l ho x hx,
    mul_zero, mul_zero]

theorem amplitude : line P 1 = line Q 1 := by
  have hu := unit hν hS hp h hP
  have hv := unit hν hS hp h hQ
  obtain ⟨_, _, hr, hk⟩ := normalized_reconstruction hν hS hp hP hu
  obtain ⟨_, _, ht, hl⟩ := normalized_reconstruction hν hS hp hQ hv
  have he (i) : read i (normalizedLaw P) = read i (normalizedLaw Q) :=
    Sparse.read_eq hr hk ht hl (kernel hν hS hp h hP hQ i.n) i.l i.compact i.separate
  have hs := normalized_scales (primary hν hS hp h hP).1 hu
  rw [index_eq hν hS hp h hP hQ] at hs
  have hw := variance_eq hr.1 ht.1 (normalized_mesh hν hS hp hP hu hr.1)
    (normalized_mesh hν hS hp hQ hv ht.1) he hp hs (normalized_scales
      (primary hν hS hp h hQ).1 hv)
    (subvolume hν hS hp hQ hv (homogeneous hν hS hp hQ hv h))
  rw [normalized_variance hν hS hp h hP, normalized_variance hν hS hp h hQ] at hw
  exact inv_injective hw

omit hP hQ in
theorem unique : (clusterLaws ν S p).Subsingleton := by
  intro P hP Q hQ
  apply Magnetic.eq_of_kernel hν hS hp hP hQ
  intro n l x hx
  have he := kernel hν hS hp h hP hQ n l x hx
  erw [normalizedKernel, normalizedKernel, amplitude hν hS hp h hP hQ] at he
  exact mul_left_cancel₀ (pow_ne_zero n
    (inv_pos.mpr (Real.sqrt_pos.mpr (unit hν hS hp h hQ))).ne') he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Visible
