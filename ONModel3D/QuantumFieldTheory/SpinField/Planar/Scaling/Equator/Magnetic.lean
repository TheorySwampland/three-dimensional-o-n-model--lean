module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate
import NonzeroQFT.AngularVolume

/-!
# Magnetic kernels of all probe-normalized cluster laws

The kernel is intrinsic to the law. Its real entries separate the
cluster set, and changing the spacing by a factor r changes the field
unit by the actual gain of the point on the dilation orbit.
-/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Stress (position)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {μ η : FieldLaw 2}
    {n : ℕ} {y : Config 2 n}

/-- Evaluate the same sites before and after dilating an arbitrary
realizing sequence. The original law need not be a fixed point. -/
theorem kernel_act (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (r : Spacing)
    (l : Fin n → Fin 2) (hi : Function.Injective y) :
    kernel μ n l y =
      Orbit.gain p r μ ^ n * kernel (Orbit.act p r μ) n l (fun i => r.val • y i) := by
  obtain ⟨a, ha, hl⟩ := hμ
  let b j := Dilation.mesh r (a j)
  let x j := Collision.cell (a j) ∘ y
  have hb : Vanishing b := Orbit.mesh_vanishing ha (u := fun _ => r) tendsto_const_nhds
  have ht : Tendsto (fun j => (b j).val / (a j).val) atTop (𝓝 r.val) :=
    tendsto_const_nhds.congr fun j => (mul_div_cancel_right₀ _ (a j).property.ne').symm
  have hg := ratio hν hS hp ha hl hb r.property ht
  have hx : Tendsto (fun j => position (a j) ∘ x j) atTop (𝓝 y) :=
    rounded_limit ha tendsto_const_nhds
  have hx' : Tendsto (fun j => position (b j) ∘ x j) atTop (𝓝 (fun i => r.val • y i)) := by
    refine tendsto_pi_nhds.mpr fun i => (ht.smul (tendsto_pi_nhds.mp hx i)).congr fun j => ?_
    exact (Stress.Fixed.Construction.Magnetic.position_change (a j) (b j) (x j i)).symm
  have hi' : Function.Injective (fun i => r.val • y i) := fun i j h =>
    hi (smul_right_injective _ r.property.ne' h)
  have hv := tendsto hν hS hp hb (Orbit.fixed_mesh hν hS hp ha hl r).1 l hi' hx'
  refine tendsto_nhds_unique (tendsto hν hS hp ha hl l hi hx) (((hg.pow n).mul hv).congr fun j => ?_)
  rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (probeUnit ν S p (b j)).property.ne')]

/-- The separated values distinguish the normalized laws, even when the
two realizations have different microscopic contact contributions. -/
theorem eq_of_kernel (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hη : η ∈ clusterLaws ν S p)
    (he : ∀ k (l : Fin k → Fin 2) (x : Config 2 k), Function.Injective x →
      kernel μ k l x = kernel η k l x) : μ = η := by
  obtain ⟨_, _, hm, hk, _⟩ := reconstructs hν hS hp hμ
  obtain ⟨_, _, hn, hj, _⟩ := reconstructs hν hS hp hη
  apply Selection.Separate.eq hν hS hp hμ hη
  intro i
  rw [Selection.Separate.read, Selection.Separate.read,
    FirstZero.Ball.reading hm.1 hk _ _ i.compact i.separate,
    FirstZero.Ball.reading hn.1 hj _ _ i.compact i.separate]
  apply integral_congr_ae
  filter_upwards [ae_injective_config i.n] with x hx
  rw [he i.n i.l x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic
