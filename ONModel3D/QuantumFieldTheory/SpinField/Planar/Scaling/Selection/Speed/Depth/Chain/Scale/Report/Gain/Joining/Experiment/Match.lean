module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Matching

/-! The finite group acts only on positions, payoffs and the deepest
sensor readings. Every corrected row above the cut is unrestricted. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Finset Filter MeasureTheory Reference Carrier
open StatisticalMechanics NonGaussian
open UniqueCFT.Report (Law)
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open LayerBridge.Exterior (read)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] {m i k N : ℕ} {ι : Type}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {l : Filter ι}
    {H : Word A m → Law A} {β : Group3 →* Equiv.Perm A}

open Carrier.Spin (turn)

namespace Sample

def Symmetry (a : Sample A m) (β : Group3 →* Equiv.Perm A) (H : Word A m → Law A)
    (g : Group3) (S : Finset Site) : Prop :=
  let R := a.layout.grow (a.depth+1)
  ∃ p : Turn a.layout A, p.Central β g S ∧
    (∀ z y, a.prices.factor (p.target z) (p.move z y) = a.prices.factor z y) ∧
    ∀ z d, ∃ c, p.color z d = (β c).symm ∧ ∀ σ,
      Twins ((a.bottom H).original H a.depth) H β c
        (read R.region σ) (read R.region (turn g⁻¹ σ)) a.depth
        (R.down a.depth z.val d) (R.down a.depth (p.target z).val (p.localMap z d))

variable {u : ι → Sample A m} {K : Channel (width m) A}

theorem turns (hν : IsFreeBoundaryState betaChi ν)
    (D : ι → ℕ → Site → Word A m → Law A)
    (hc : Meet.Mixing.Interior K) (hr : H = Meet.Terminal.rule hc 0)
    (hk : Tier.Respects β K) (hs : ∀ g S, ∀ᶠ j in l, (u j).Symmetry β H g S) :
    (family H u hν D).Turns l β := by
  intro g S
  filter_upwards [hs g S] with j hj
  obtain ⟨p,hp,hw,he⟩ := hj
  have hn : Calibration.Equivariant β (fun w => (H w).mass) := by
    rw [hr]
    exact Calibration.equivariant_rule hc hk
  have hm := p.matches hw hn ((u j).bottom H |>.top_agrees H) he
  exact ⟨p,⟨hm.weight,hm.sensor⟩,hp⟩

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
