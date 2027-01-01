module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Representative

/-! One ordinary Euler identity and one narrower marked chart
suffice for all tests of the next degree at a larger width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Filter Network Network.Flow
open Letter.Period
open Magnetic.Germ (sample)
open Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries

namespace Bare.Rooted

variable {κ : Type} {F : Frame κ} {o : F.Tables} {a : Grade.Gain F o}
    {r M : ℕ} {Z I : Fin r → MvPowerSeries (Fin r) ℝ}
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ} {μ θ : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4096

variable {τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {V : Flow.Family → ℝ} {s : F.Solvable τ N r o V}

open Magnetic.Germ (specialize)
open UniqueCFT.Rigidity.Arc (Jet)
open scoped Matrix

theorem response_dot (d : a.Reading s.response) (hz : ∀ i, constantCoeff (Z i) = 0)
    (hμ : 0 < μ.val) (hw : μ.val < θ.val) (hu : θ.val ≤ 1/10)
    (h : ChartPrint a Z Y M μ x)
    {W : Matrix (Fin r) (Fin r) (Separated.Quotient Z M)}
    (hW : Joint.Arc.Bare s Z I Y M W) :
    Joint.Arc.MeasuredDot Z (scaled F (a.raised Y) θ.val) M := by
  intro ψ ν
  obtain ⟨φ,hφ⟩ := Joint.Arc.lower hz le_rfl ψ
  have he := hW μ θ hμ hw hu (a.down ∘ x) ((a.down.analyticAt _).comp h.analytic)
    (by rw [Function.comp_apply,h.base,a.down_slice]) h.ordinary M le_rfl φ ψ hφ
  let g := ((Separated.along le_rfl φ).mapMatrix W) *ᵥ fun j => Jet.dot M (specialize ψ (I j))
  let L (i : Fin r) (z : Fin r → ℝ) := d.flow μ.val θ.val (x z) (Pi.single i 1)
  have hl (i) : AnalyticAt ℝ (L i) 0 :=
    Flow.analytic_apply ((d.flow_analytic (η := μ) (β := θ) hw).comp_of_eq h.analytic h.base)
      analyticAt_const
  obtain ⟨y,hy⟩ := Joint.Arc.tested (ψ := φ) hl g ν
  refine ⟨y,fun i => (hy i).trans (congrArg ν ?_)⟩
  dsimp only [L]
  rw [Grade.Gain.scaled_raised,map_smul,
    show ∀ (c : ℝ) (z : Jet ℂ (M+1)), Jet.dot M (c • z) = c • Jet.dot M z
      from fun c z => map_smul ((Jet.dot M).restrictScalars ℝ) c z,he,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [d.flow_sample (η := μ) (β := θ) hw h.analytic h.base,Grade.Gain.along_smul,smul_mul_assoc]
  rfl

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
