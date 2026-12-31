module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Tensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Word

/-! Products of separated positive-time tests determine each
magnetic vacuum vector. Tensor entries can be combined before
or after taking these matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion

open Critical MeasureTheory Filter NonGaussian
open Axis.Purity.Insert (Grid Column)
open Equator.Loop.Time.Light.Plane (Hilbert nested_le origin)
open Planar.Recovery.Plane (Realization space project common)
open Planar.Recovery.Plane.Embedding (j)
open Planar.Recovery.Plane.Cone.Physical (translation translation_vacuum)
open Thermal.Dose.Transport.Physical (inverse inverse_apply inversion scaling)
open Thermal.Dose.Transport.Physical.Mesh (Surface)
open Equator.Quiet.Level.Disk (physical_radius scale_one scale_keeps kelvinChange kelvin_pairs)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν U t)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (c : Realization ρ ν.toMeasure g.Q π Y
      (fun i => Planar.Recovery.Strong.Mesh.field g.F (probeUnit ν g.F g.p) (g.a i)))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (d : Surface c hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale)
    (X : Column g)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "J" => j c hν g.raw g.vanishing g.limit hn g.large (nested_le U hW) g.speed g.scale
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends
local notation "V" => inverse (inversion d.speed) Θ (scaling d.speed) 0
local notation "R" => travel (translation hν hW g.tends)
local notation "hm₀" => common hν g.raw g.vanishing g.limit hn


open Axis.Purity.Insert.Vacuum (packet packet_ae factor)
open Element (Admissible)
open FirstZero.Ball (integrate)
open Planar.Stress (Tensor)
open QFTInfra.Foundation

theorem ext {x y : H} (hx : x ∈ Set.range J) (hy : y ∈ Set.range J)
    (h : ∀ {n : ℕ} (l : Fin n → Fin 2) {f : Fin n → RealTest}, Admissible f →
      ⟪J (project g.Q (packet g l f)),x⟫_ℂ = ⟪J (project g.Q (packet g l f)),y⟫_ℂ) : x = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  refine congrArg J (sub_eq_zero.mp (Axis.Divergence.Field.disjoint_total hν g.raw g.vanishing
    g.limit g.probe g.cluster hn (u-v) ?_))
  intro n l f hc hp hd
  have ht : ⟪project g.Q (packet g l f),u-v⟫_ℂ = 0 := by
    rw [← (J).inner_map_map,map_sub,inner_sub_right,h l (f := f)
      ⟨hc,fun i _ hx => hp i hx,hd⟩,sub_self]
  have hv : ⟪(u-v).val,packet g l f⟫_ℂ = 0 := by
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (u-v) (packet g l f),
      ← inner_conj_symm]
    exact (congrArg (starRingEnd ℂ) ht).trans (map_zero _)
  rw [L2.inner_def] at hv
  refine Eq.trans (integral_congr_ae ?_) hv
  filter_upwards [packet_ae g l f] with ω hω
  rw [RCLike.inner_apply,hω,mul_comm]
  rfl

variable {g}

def weighted (A : Tensor) (a : ℝ) (z : ℂ) : H :=
  ∑ i, ∑ k, (A i k : ℂ) • wave hW X i k a z

theorem weighted_magnetic (A : Tensor) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    weighted hW X A a z ∈ Set.range J := by
  change _ ∈ LinearMap.range (J).toLinearMap
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (magnetic c hn hW X i k ha z)

theorem testing {n : ℕ} (l : Fin n → Fin 2) {f : Fin n → RealTest}
    (hf : Admissible f) (A : Tensor) {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ⟪J (project g.Q (packet g l f)),weighted hW X A a z⟫_ℂ =
      ((Axis.Purity.Insert.Vacuum.factor g.Q n * integrate (marked X l (position a z) A) f : ℝ) : ℂ) := by
  rw [expansion X hf (show 0 < position a z 0 by rwa [position_zero])]
  simp only [weighted,inner_sum,inner_smul_right,matrix g c hn hW X l hf _ _ ha z,
    Finset.mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
