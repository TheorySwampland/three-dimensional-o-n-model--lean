module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.First

/-! Allow any further lower bounds on the frame cost after fixing the short unit. The first frame is the only field replaced in the layout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label averaged)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen fixedEigen_finite)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)]
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))


variable {s e u} {hν : IsFreeBoundaryState betaChi ν}

def Layout.Allows (l : Layout hν S p s e u) (P : Layout hν S p s e u → Prop) :=
  ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∀ f : l.Panel,
    f.frame.ends.unit.val = (((3^l.a:ℕ):ℝ)^k)⁻¹ → f.frame.cost = T →
    Flow.Room.Spacious f.frame f.tuning f.frame.bound → P {l with first := f}

variable {l : Layout hν S p s e u} {P V : Layout hν S p s e u → Prop}

theorem Layout.Allows.and (h : l.Allows P) (g : l.Allows V) :
    l.Allows (fun a => P a ∧ V a) := by
  filter_upwards [h,g] with k hk hg
  filter_upwards [hk,hg] with T ht ht' f he hf hr
  exact ⟨ht f he hf hr,ht' f he hf hr⟩

theorem Layout.Allows.pick (h : l.Allows P) (hl : l.Projected) (hg : 64 ≤ l.R.val*l.A) :
    ∃ a : Layout hν S p s e u, Flow.Room.Spacious a.first.frame a.first.tuning a.first.frame.bound ∧
      a.Projected ∧ 64 ≤ a.R.val*a.A ∧ P a := by
  obtain ⟨_,h₁,h₂⟩ := (l.panels.and h).exists
  obtain ⟨_,⟨f,he,hf,hr⟩,ht⟩ := (h₁.and h₂).exists
  exact ⟨{l with first := f},hr,hl,hg,ht f he hf hr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
