module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Localized
import Mathlib.Tactic.FinCases

/-! Vacuum inversion in the time column. Uniform removal of the
heat permits the inverted transverse point to move with the height. -/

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


open Axis.Purity.Insert (germ germ_zero)
open Planar.Stress (Tensor)
open QFTInfra.Foundation (radius)
variable {g} {z : ℂ}

local notation "U₀" => Radial.time R
local notation "T₀" => tensorGerm hW X

set_option maxHeartbeats 700000 in
theorem wave_limit {v : H} (hv : v ∈ orbit U₀) (i k : Fin 3)
    {a : ℝ → ℝ} {y : ℝ → ℂ} (ha : Tendsto a (𝓝[>] 0) (𝓝[>] 0))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 z)) :
    Tendsto (fun s => ⟪v,wave hW X i k (a s) (y s)⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Trace.trace T₀ v Ω (i,k) z)) := by
  have ho : Ω ∈ orbit U₀ := fixed_orbit fun t => stationary (g := g) hW (t,0)
  have h := Trace.uniform T₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hv ho (i,k)
  have hc := Trace.continuous_boundary T₀ (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hv ho (i,k)
  have h' : TendstoUniformly (fun s => Trace.matrix T₀ v Ω (i,k) (a s))
      (Trace.boundary T₀ v Ω (i,k)) (𝓝[>] 0) := fun _ hu => ha.eventually (h _ hu)
  refine (h'.tendsto_comp (hc.continuousAt (x := (0,z)))
    (tendsto_const_nhds.prodMk_nhds hy)).congr fun s => ?_
  rw [Trace.matrix,stationary (g := g) hW]
  rfl

set_option maxHeartbeats 700000 in
theorem column_limit {v : H} (hv : v ∈ orbit U₀) (z : ℂ) :
    Tendsto (fun s => -⟪v,wave hW X 0 0 s z⟫_ℂ) (𝓝[>] 0)
      (𝓝 (Trace.trace (germ hW X) v Ω 0 z)) := by
  have ho : Ω ∈ orbit U₀ := fixed_orbit fun t => stationary (g := g) hW (t,0)
  have h := Trace.uniform (germ hW X) (travel_shift (translation hν hW g.tends))
    (plane_commute hν hW g.tends) (plane_clock hν hW g.tends)
    (plane_symm hν hW g.tends) hv ho 0
  refine (h.tendsto_at (0,z)).congr fun s => ?_
  rw [Trace.matrix,stationary (g := g) hW,germ_zero,_root_.neg_apply,map_neg,inner_neg_right]
  rfl

private theorem collapse (z : ℂ) (v : H) :
    (∑ i, ∑ k, (((1 : Tensor) i 0 * (1 : Tensor) k 0 : ℝ) : ℂ) *
      Trace.trace T₀ v Ω (i,k) z) = Trace.trace T₀ v Ω (0,0) z := by
  simp [Matrix.one_apply,Fin.sum_univ_three]

set_option maxHeartbeats 700000 in
theorem trace {v : H} (hv : v ∈ orbit U₀) (hi : V v ∈ orbit U₀) (hz : z ≠ 0) :
    ((‖z‖ ^ 6 : ℝ) : ℂ) * Trace.trace (germ hW X) v Ω 0 z =
      Trace.trace (germ hW X) (V v) Ω 0 ((‖z‖^2)⁻¹ • z) := by
  let y := (‖z‖^2)⁻¹ • z
  have hy : Tendsto (fun a => ratio a z • z) (𝓝[>] 0) (𝓝 y) :=
    (ratio_limit hz).smul_const z
  have hl := ((Complex.continuous_ofReal.tendsto _).comp ((radius_limit z).pow 6)).mul
    (column_limit hW X hv z)
  have hr := (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun k _ =>
      ((Complex.continuous_ofReal.tendsto _).comp (rotated_limit hz i k)).mul
        (wave_limit hW X hi i k (height_limit hz) hy)).neg
  rw [collapse] at hr
  have he := tendsto_nhds_unique
    (wave_limit hW X hi 0 0 tendsto_id (tendsto_const_nhds (x := y))).neg
    (column_limit hW X hi y)
  rw [he] at hr
  refine tendsto_nhds_unique_of_eventuallyEq hl hr ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change ((radius (position a z) ^ 6 : ℝ) : ℂ) * -⟪v,wave hW X 0 0 a z⟫_ℂ = _
  rw [mul_neg,pairing c hn hW d X ha z]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Inversion
end
