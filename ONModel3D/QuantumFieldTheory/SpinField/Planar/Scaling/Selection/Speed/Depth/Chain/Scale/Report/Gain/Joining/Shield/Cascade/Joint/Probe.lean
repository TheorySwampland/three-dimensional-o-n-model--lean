module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint.Raw

/-! Every cylindrical approximation gives a spin test supported in the assigned box. Its local law converges along the single unaltered mesh sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint

open Critical NonGaussian Filter MeasureTheory
open QFTInfra.Foundation (Point)
open Letter.Packet.Field
open Recovery.Strong
open Critical.Interaction (radius)
open scoped Classical Topology

local notation "Φ" => Field 2
local notation "Ω" => SpinConfiguration 2

variable {μ Q : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Δ : ℝ}
    {z : Spacing → Spacing} {a : ℕ → Spacing}
    {U : Set (Point 2)} {X Y : Field 2 → ℝ}

open Planar.Recovery (location)
open Annulus (region beyond)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection translate)
variable {T : ℝ} {b r R : Spacing} {m : ℕ}

open Stress.Fixed Stress.Fixed.Construction
open Division (UnitTest)
open Finset
variable {c : Strip T} {n j k : ℕ}

namespace Draw

variable (w : Draw μ c)

def probe (S : LatticeFamily) (z : Spacing → Spacing) (b : Spacing) (n j : ℕ) : Observable :=
  w.test n j ∘ sample S z b

theorem local_sample (hS : IsRawField S) (z : Spacing → Spacing) (b : Spacing)
    (n : ℕ) (hj : j < c.count) :
    IsBoundedObservable (w.probe S z b n j) ∧
    DependsOn (w.probe S z b n j) (box (extent b (c.radius j)) : Set Site) ∧
    ∀ σ, w.probe S z b n j σ ∈ Set.Icc (0:ℝ) 1 := by
  have hu : UnitTest (w.probe S z b n j) :=
    ((w.tracks _ hj).bounded n).comp (lattice_scaled hS z b).1
  refine ⟨⟨hu.1,1,hu.bound⟩,?_,hu.2⟩
  intro σ τ h
  apply Magnetic.local_lattice hS z b (w.localize n j hj).measurable
  exact fun y hy => h _ (location_in hy)

theorem one (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S z (a k)) atTop (𝓝 μ))
    (n : ℕ) (hj : j < c.count) :
    Tendsto (fun k => ∫ σ, w.probe S z (a k) n j σ ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, w.test n j ω ∂μ.toMeasure)) :=
  moving hS hl (tendsto_const_nhds (x := (0:ℝ))) (F := fun ω _ => w.test n j ω)
    ((w.localize _ _ hj).continuous.comp continuous_fst)
    (fun ω _ => ((w.tracks _ hj).bounded n).2 ω)

theorem prefix_sample (z : Spacing → Spacing) (b : Spacing) (n j : ℕ) (σ : Ω) :
    history (w.probe S z b n) j σ = history (w.test n) j (sample S z b σ) := rfl

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Joint
end
