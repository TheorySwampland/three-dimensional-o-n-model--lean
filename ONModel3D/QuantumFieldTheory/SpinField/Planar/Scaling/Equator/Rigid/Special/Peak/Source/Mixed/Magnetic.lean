module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Monomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Primary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Zoom

/-! The magnetic part of the mixed table agrees simultaneously
at every separated configuration with the kernel of the primary
law, in the actual smoothed lattice unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

open Peak.Wall (terminal)
open Axis.Purity.Insert (Grid)
open Selection.Network.Mobius.Table (monic sample_limit clean_monic value_monic symmetric
  value_stretch stretch push_monic)
open Equator.Rigid (normalizedKernel)
open Equator.Law (dimension)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {X : ℕ → Observable} {m : ℕ} (A : Table u ν t X)
    (hP : g.Q ∈ primaryLaws ν g.F g.p) (k : Fin m → Fin 2) {z : Config 2 m}

include hP

theorem Table.magnetic_value (hz : Function.Injective z) :
    A.H m (some ∘ k) z = Selection.Network.Mobius.Table.value (normalizedKernel g.Q) (monic k z) := by
  have hm : Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ (g.cell i ∘ z))
      u (𝓝 z) := tendsto_pi_nhds.mpr fun j =>
    position_mesh g ((g.follows_cell (z j) (mem_univ _)).mono_left g.large)
  have hs := (Radial.primary_dimension hν g.raw g.probe hP).1
  have hc := ((calibration_limit g hP hs).mono_left g.large).pow m
  have hl := hc.mul ((A.read (some ∘ k)).moving hz hm)
  rw [one_pow, one_mul] at hl
  have hv := (sample_limit hν g.raw g.probe g.vanishing g.limit
    (clean_monic k hz (fun _ => mem_univ _)) g.follows_cell).mono_left g.large
  refine tendsto_nhds_unique hl (hv.congr fun i => ?_)
  rw [product, Transfer.productWord, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => grid_monomial g g.cell k z i σ)

theorem Table.magnetic_kernel (hz : Function.Injective z) :
    A.H m (some ∘ k) z = normalizedKernel g.Q m k z :=
  (A.magnetic_value g hP k hz).trans (value_monic
    (Selection.Network.Mobius.Table.symmetric (Radial.primary_system hν g.raw g.probe hP).geometry.conformal) k hz)

theorem Table.magnetic_scale (hz : Function.Injective z) {r : ℝ} (hr : 0 < r) :
    A.H m (some ∘ k) z =
      (r ^ dimension g.p g.Q)^m * A.H m (some ∘ k) (fun i => r • z i) := by
  have hz' : Function.Injective (fun i => r • z i) :=
    (smul_right_injective (Point 2) hr.ne').comp hz
  have ht := value_stretch (Radial.primary_system hν g.raw g.probe hP).geometry.conformal
    hr (clean_monic k hz (fun _ => mem_univ _))
  rw [A.magnetic_value g hP k hz, A.magnetic_value g hP k hz', ← ht, stretch,
    push_monic, map_smul, smul_eq_mul, Fin.prod_const]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
