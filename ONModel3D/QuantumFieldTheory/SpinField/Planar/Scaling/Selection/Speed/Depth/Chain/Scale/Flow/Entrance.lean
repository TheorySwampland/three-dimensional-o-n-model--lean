module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Round.Signal

/-! The two sine bits at the moving center have an exact derivative.
The supplementary letter is independent and has constant law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow

open Critical Filter MeasureTheory Reference
open Recovery.Layer.Band (Tree)
open Recovery.Layer.Band.Tree (child)
open Recovery.Letter
open Gain.Private (differential differential_deriv)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] {m N : ℕ}
open StatisticalMechanics StatisticalMechanics.PhaseDiagram

section
variable (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (p : RealTest) (d : Spacing)
    (ψ : RealTest) (b : Law A) (e : Tag.Gain) (freq : ℝ)

def signal (x : ℝ) (σ : Ω) (i : Site) (j : Fin 2) :=
  Seed.input ν S p d j (Seed.shifted i ψ) x σ

def tangent (x : ℝ) (σ : Ω) (i : Site) (j : Fin 2) :=
  Seed.velocity ν S p d j (Seed.shifted i ψ) x σ

def entrance (x : ℝ) (σ : Ω) (i : Site) :=
  e.response b b freq (signal ν S p d ψ x σ i)

def rate (x : ℝ) (σ : Ω) (i : Site) (a : A × Tag.Bits) :=
  fderiv ℝ (fun y => (e.response b b freq y).mass a)
    (signal ν S p d ψ x σ i) (tangent ν S p d ψ x σ i)

end

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p ψ : RealTest}
    {x freq : ℝ} {b : Law A} {d : Spacing} {e : Tag.Gain}

theorem analytic (b : Law A) (e : Tag.Gain) (freq : ℝ) (a : A × Tag.Bits) (y : Fin 2 → ℝ) :
    AnalyticAt ℝ (fun u => (e.response b b freq u).mass a) y :=
  e.response_analytic b (T := fun _ => b) (f := id)
    (fun _ => analyticAt_const) analyticAt_id freq a

theorem entrance_continuous (hS : IsRawField S)
    (x : ℝ) (i : Site) (a : A × Tag.Bits) :
    Continuous (fun σ => (entrance ν S p d ψ b e freq x σ i).mass a) := by
  have hc : Continuous (fun σ => signal ν S p d ψ x σ i) := by
    refine continuous_pi fun j => continuous_const.mul (continuous_const.mul ?_)
    exact (Observation.continuous_sample j (Seed.shifted i ψ) hS).comp
      (continuous_const.prodMk continuous_id)
  exact (continuous_iff_continuousAt.mpr fun y => (analytic b e freq a y).continuousAt).comp hc

theorem regular (hS : IsRawField S) (hx : 0 < probeNorm ν S p (Speed.spacing x))
    (σ : Ω) (i : Site) (a : A × Tag.Bits) :
    ContinuousAt (fun y : ℝ × Ω => (entrance ν S p d ψ b e freq y.1 y.2 i).mass a) (x,σ) ∧
    ContinuousAt (fun y : ℝ × Ω => rate ν S p d ψ b e freq y.1 y.2 i a) (x,σ) ∧
    HasDerivAt (fun y => (entrance ν S p d ψ b e freq y σ i).mass a)
      (rate ν S p d ψ b e freq x σ i a) x := by
  let Y := fun y : ℝ × Ω => signal ν S p d ψ y.1 y.2 i
  let Z := fun y : ℝ × Ω => tangent ν S p d ψ y.1 y.2 i
  have hy : ContinuousAt Y (x,σ) := continuousAt_pi.mpr fun j =>
    Seed.continuousAt_input hS d j (Seed.shifted i ψ) hx σ
  have hz : ContinuousAt Z (x,σ) := continuousAt_pi.mpr fun j =>
    Seed.continuousAt_velocity hS d j (Seed.shifted i ψ) hx σ
  have hd : HasDerivAt (fun y => signal ν S p d ψ y σ i)
      (tangent ν S p d ψ x σ i) x :=
    hasDerivAt_pi.mpr fun j => Seed.input_derivative hS d j (Seed.shifted i ψ) hx σ
  have ha := analytic b e freq a (Y (x,σ))
  have ht : ContDiffAt ℝ 1 (fun y => (e.response b b freq y).mass a) (Y (x,σ)) :=
    ha.contDiffAt
  have hcomp := (analytic b e freq a (signal ν S p d ψ x σ i)).differentiableAt.hasFDerivAt.comp_hasDerivAt x hd
  exact ⟨ha.continuousAt.comp hy,((ht.fderiv_right (m := 0)
    (by norm_num)).continuousAt.comp hy).clm_apply hz,
    hcomp⟩

theorem entrance_color (hS : IsRawField S)
    (x : ℝ) (g : Tag.Color) (U : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2) (hg : g.Acts U)
    (σ : Ω) (i : Site) :
    g.Carries (Tag.marginal (entrance ν S p d ψ b e freq x σ i))
      (Tag.marginal (entrance ν S p d ψ b e freq x (rotateConfig U σ) i)) := by
  have he : signal ν S p d ψ x (rotateConfig U σ) i = g.act (signal ν S p d ψ x σ i) :=
    funext fun j => input_color hS hg d j (Seed.shifted i ψ) x σ
  rw [entrance,entrance,Tag.marginal_response,Tag.marginal_response,he]
  exact g.carries_law _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Flow
end
