module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Half.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Lift.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel

/-! On the physical net the magnetic projections exchange windows across separating lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Critical Scaling Filter MeasureTheory Set StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le origin localNet Hilbert)
open UniqueCFT.Entropy
open Scaling.Equator.Contact.Outer (sites)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback)
open Planar.Recovery.Plane (Realization space vacuum)
open Planar.Recovery.Plane.Arm.Diagonal (net)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {p : RealTest}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "Ω" => origin hν (nested_le U hW) (ht.mono_left hu)
local notation "N" => localNet hν (nested_le U hW) (ht.mono_left hu)
local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "H" => Hilbert hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

private theorem projection_eq {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (i : E →ₗᵢ[ℂ] K) (k : F →ₗᵢ[ℂ] K) (h : range i = range k) :
    i.toContinuousLinearMap.comp i.toContinuousLinearMap.adjoint =
      k.toContinuousLinearMap.comp k.toContinuousLinearMap.adjoint := by
  apply ContinuousLinearMap.ext
  intro x
  let y := i (i.toContinuousLinearMap.adjoint x)
  have hy : y ∈ range k := h ▸ mem_range_self _
  obtain ⟨u,hu⟩ := hy
  have hzero : k.toContinuousLinearMap.adjoint (x - y) = 0 := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right,inner_zero_right]
    obtain ⟨w,hw⟩ : k v ∈ range i := h ▸ mem_range_self v
    change inner ℂ (k v) (x - y) = 0
    rw [← hw,inner_sub_right,sub_eq_zero]
    change _ = inner ℂ (i w) (i _)
    rw [i.inner_map_map]
    exact (ContinuousLinearMap.adjoint_inner_right i.toContinuousLinearMap w x).symm
  have hux : k.toContinuousLinearMap.adjoint x = u := by
    have hs := map_sub k.toContinuousLinearMap.adjoint x y
    rw [hzero] at hs
    rw [sub_eq_zero.mp hs.symm,← hu]
    exact congrArg (fun T : F →L[ℂ] F => T u) k.adjoint_comp_self
  change y = k (k.toContinuousLinearMap.adjoint x)
  rw [hux,hu]

include r hν hS ha hl hn hu hW ht he in
/-- Local algebras on the two sides of separating lines exchange between magnetic projections. -/
theorem exchange_physical (hp : p ≠ 0) (X Y : Set ℂ) (hX : IsOpen X) (hY : IsOpen Y)
    (hb : Bornology.IsBounded X) (hsep : ∀ y ∈ Y, ∃ a b, X ⊆ side a b ∧ y ∈ far a b) :
    ∀ A ∈ N X, ∀ B ∈ N Y,
      let q := (J).toContinuousLinearMap.comp (J).toContinuousLinearMap.adjoint
      q * A * q * B * q = q * B * q * A * q := by
  intro A₀ hA₀ B₀ hB₀
  have hQ : μ ∈ clusterLaws ν S p := ⟨a,ha,hl⟩
  obtain ⟨M,W',hM,_,_⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  obtain ⟨E,hE,hI,hC,A,hr,had,hA,hw⟩ := hM.2.2.2.1.vacuum
  let := hE
  let := hI
  let := hC
  obtain ⟨D,i,hrange,⟨K⟩,hL,_,_⟩ := _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.on_physical r hν hS ha hl hu hW ht he hp hM hr had hA hw
  have hgen := (Planar.Recovery.Plane.Physical.generation hν hS ha hl hn hu hW ht he).generated
  have hcomm := compress_commute hL K hgen
    (Lower.Surface.open_compatible _ hgen)
    (fun C hC hne => Planar.Recovery.Plane.Physical.cyclic hν hS ha hl hn hu hW ht he C hC hne)
    hX hb hY hsep hA₀ hB₀
  have h := corner_exchange hcomm
  rw [projection_eq i J hrange] at h
  exact h

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
