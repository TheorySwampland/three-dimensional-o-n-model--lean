module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Inputs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Real

/-! Choose the constants of the physical estimate once for the whole real
family. Individual indices can have different restarts and limiting tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment

open Filter Finset MeasureTheory Reference Carrier

open Meet.Terminal (rule)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open History (Stage)
open Carrier.Balance (Book)
open Carrier.Tier (Slim Respects)

open scoped Classical Topology

open Spectrum (Base)
open StatisticalMechanics NonGaussian

variable {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {m j j₀ L₀ M N : ℕ} {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {r : Tier.Route A (Word A m)} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {s : List (Stage (Word A m × U))} {t : Carrier.Balance.Track A r J b G}
    {β : Group3 →* Equiv.Perm A} {q : Letters A} {p : Letters (Word A m)}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {ι : Type} {l : Filter ι}
    {f : Family ι A ν m} {κ δ : ℝ}

open Growth.Private (Budget frame)
open Joining.Projection (costAt)
open Real (exp)

variable {a : Rates} {y : Base β K q} {z : Calibration.Series β y.interior N a.H}

def Admits (a : Rates) (ν : ProbabilityMeasure (SpinConfiguration 2))
    (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A)
    (t : Balance.Track A r J b G) (s : List (Stage (Word A m × U))) (q : Letters A) : Prop :=
  ∃ y : Base β K q, ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (f : Family ι A ν m),
    ∃ N ≥ a.M, ∃ z : Calibration.Series β y.interior N a.H, Inputs a f l t s y z

def Rates.parameters (a : Rates) (A : Type) [Fintype A] [Nonempty A]
    (m j₀ j : ℕ) (hκ : 0 < κ) (hδ : 0 < δ) : Passage.Parameters :=
  ⟨a.seed,a.M,j₀,j,a.depth,Seed.Floor.constant A m a.seed.κ,κ,δ,a.d,a.E,a.price,a.H,
    a.order,Seed.Floor.constant_pos a.seed.floor m,hκ,hδ,a.rate,a.cost,a.positive,a.rows⟩

theorem Admits.realizes (h : Admits a ν β K t s q) (j₀ j : ℕ)
    (hκ : 0 < κ) (hf : ∀ w x, κ ≤ (r.kernel w).mass x / 2)
    (hb : Budget t s K hc δ a.d a.E) :
    (a.parameters A m j₀ j hκ hb.price).Realizes ν β K t s q := by
  obtain ⟨y,ι,l,hl,f,N,hN,z,hz⟩ := h
  obtain ⟨p,w,ho,hv⟩ := hz.launch j₀ j hκ hf hb
  exact ⟨y,ι,l,hl,f,N,hN,z,p,w,ho,hz.screens.wide,hz.screens.stages,hv⟩

theorem realizes {I : Type} {l' : Filter I} {q' : I → Letters A}
    (j₀ j : ℕ) (hb : Budget t s K hc δ a.d a.E)
    (h : ∀ᶠ i in l', Admits a ν β K t s (q' i)) :
    ∃ u : Passage.Parameters, ∀ᶠ i in l', u.Realizes ν β K t s (q' i) := by
  obtain ⟨κ,hκ,hk⟩ := K.positive
  have hf (w : Word A m) (x : A) : κ/2 ≤ (r.kernel w).mass x / 2 := by
    rw [hb.matchRule]
    exact div_le_div_of_nonneg_right (hk _ x) zero_le_two
  exact ⟨a.parameters A m j₀ j (half_pos hκ) hb.price,
    h.mono fun _ hi => hi.realizes j₀ j (half_pos hκ) hf hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
