module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Model.Smooth

/-! Fix the sensor moment sequence and the seed tariff once for an axis.
The grouped scale of each restart is another radius of that same axis. -/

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

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {r : Tier.Route A (Word A m)} {κ η : ℝ} {u : ι → Sample A m}
    {D : ι → ℕ → Site → Word A m → Law A}

open History (Stage)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

namespace Profile

variable {L : ℕ}

def OnAxis (u : ι → Sample A m) (y : ∀ j, Profile ν r κ η (u j).depth)
    (l : Filter ι) (L : ℕ) : Prop :=
  ∀ᶠ j in l, ∃ n, (y j).scale = Chain.radius m L n

theorem OnAxis.model_radius (h : OnAxis u y l L)
    (hν : IsFreeBoundaryState betaChi ν) (D : ι → ℕ → Site → Word A m → Law A) :
    ∀ᶠ j in l, ∃ n, (model (u := u) hν D y).L j = Chain.radius m L n := by
  filter_upwards [h] with j hj
  obtain ⟨n,hn⟩ := hj
  refine ⟨n+((u j).depth+1),?_⟩
  change combine (extent m (u j).depth) (y j).scale = _
  rw [hn]
  exact (Spin.family_radius (ℓ := fun i => Chain.radius m L (n+i))
    (m := m) (fun _ => rfl) (u j).depth).symm

def Uniform (ν : ProbabilityMeasure (SpinConfiguration 2)) (m L : ℕ) (κ C : ℝ)
    (start j : ℕ) (M d : ℝ) (c : Seed.Controls) : Prop :=
  ∀ {ι A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {l : Filter ι} {f : Family ι A ν m} {r : Tier.Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    (x : Seed.Model f κ) (t : Balance.Track A r J b G),

      x.Covers l → x.Screen t l start j M d → x.Density t l C →
      (∀ᶠ i in l, ∃ n, x.L i = Chain.radius m L n) → Seed.Source l (x.trial t) c

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hs : Steady ν m L) (hL : 1 ≤ L)
    (hκ : 0 < κ) (hu : κ ≤ 1) (C : ℝ) {start : ℕ} (ha : 8 ≤ start) (j : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hd : 0 < d) :
    ∃ c : Seed.Controls, c.k = 256 ∧ c.κ = κ ∧ Uniform ν m L κ C start j M d c := by
  obtain ⟨B,_,hb⟩ := Seed.Model.smooth hν hs hL
  obtain ⟨c,hc,hc',h⟩ := Seed.Model.uniform hν m hκ hu B C ha j hM hd (by decide : 256 ≤ 256)
  refine ⟨c,hc,hc',?_⟩
  intro ι A U _ _ _ _ _ _ _ _ l f r J b G x t hx h₁ h₂ h₃
  exact h x t hx h₁ h₂ (hb x h₃)

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
