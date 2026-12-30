module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Clock.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.MirrorCap.Shift.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Ring

/-! Expectation and domain of the time-translation generator on
the physical spherical source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap

open Critical Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace Real
open Critical.Interaction NonGaussian
open Loop.Time
open Light.Plane (nested_le Hilbert)
open Rigid.Special.Axis.Dilation (Space power unit along)
open UniqueCFT.Diamond.Domain (energy)
open UniqueCFT.Geometry.Wedge (Motion)
open Thermal.Dose.Transport.Physical (heat_time)
open Planar.Recovery.Plane (Realization stationary mirror_preserving)
open Planar.Recovery.Plane.Embedding (j j_heat)
open Sphere (vector vector_norm freeEnergy calibrate)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {x : ℕ → Ξ → SpinConfiguration 2} {X : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing} {Δ : ℝ}
    (r : Realization ρ ν.toMeasure Q x X (fun n => Planar.Recovery.Strong.Mesh.field S
      (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hd : Scales Q Δ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hw : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "G" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hw ht he
local notation "R" => Planar.Recovery.Plane.Cone.Physical.translation hν hw (ht.mono_left hu)
local notation "V₀" => nested_le U hw
local notation "τ" => ht.mono_left hu
local notation "ξ" => vector r hν hS hp ha hl hd hu V₀ ht he

theorem generator {V : ℝ → Motion (Hilbert hν V₀ τ)} (S₀ : Space G R V)
    (hc : Conformal (Magnetic.kernel Q) Δ) (T : ℝ) :
    ξ T ∈ (along R unit).generatorDomain ∧
      power R unit (ξ T) = Δ/(3*π) * (T * deriv (freeEnergy hν hS hp ⟨a,ha,hl⟩ hd) T) := by
  have h := S₀.clock_continues
  have heat {s : ℝ} (hs : 0 ≤ s) (x : Hilbert hν V₀ τ) :
      h.heat.T s x = Light.Plane.time hν V₀ τ ((s:ℂ)*Complex.I) x :=
    heat_time hν hS ha hl hn hu hw ht he S₀ hs x
  obtain ⟨C,hC⟩ := heat_bound r hν hS hp ha hl hd hu V₀ ht he T
  have hm : ξ T ∈ (along R unit).generatorDomain := by
    refine Clock.domain h (C := C) (fun s hs => ?_)
    rw [heat hs.1.le]
    exact hC s hs
  refine ⟨hm,?_⟩
  have hd₁ := (h.heat.derivative _ hm 0 self_mem_Ici)
  have hd₂ := HasDerivWithinAt.inner ℂ ((hasDerivAt_const (0:ℝ) (ξ T)).hasDerivWithinAt) hd₁
  have hd₃ : HasDerivWithinAt (fun s => (⟪ξ T,h.heat.T s (ξ T)⟫_ℂ).re)
      (-(power R unit (ξ T))) (Ici 0) 0 := by
    simpa only [Function.comp_def,Complex.reCLM_apply,h.heat.zero,inner_neg_right,
      inner_zero_left,add_zero,Complex.neg_re,power] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd₂
  have hd₄ := time_energy r hν hS hp ha hl hd hu V₀ ht he hc T
  have hd₅ : HasDerivWithinAt (fun s => (⟪ξ T,h.heat.T s (ξ T)⟫_ℂ).re)
      (-(Δ/(3*π)) * (T * deriv (freeEnergy hν hS hp ⟨a,ha,hl⟩ hd) T)) (Ici 0) 0 :=
    hd₄.congr_of_mem (f₁ := fun s => (⟪ξ T,h.heat.T s (ξ T)⟫_ℂ).re)
      (fun s hs => by rw [heat hs]) self_mem_Ici
  have heq := (uniqueDiffWithinAt_Ici 0).eq_deriv _ hd₃ hd₅
  rw [neg_mul] at heq
  exact neg_injective heq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap
