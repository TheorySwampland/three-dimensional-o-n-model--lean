module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Realize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Assembly

/-! Select one private disclosure and all bounds before the index filter,
its stationary laws and the individual visits to the real family. -/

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
open Joining.Projection (costAt)
open Joining.Shield.Layer (Target)
variable {U : Type} [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {J : Word A m → Law U} {b : U → A} {G : Balance.Book (Word A m) U}
    {s : List (Stage (Word A m × U))} {t : Balance.Track A r J b G}
    {L₀ : ℕ} {d E : ℝ} {hν : IsFreeBoundaryState betaChi ν}
    {y : ∀ j, Profile ν r κ η (u j).depth}

open Spectrum (Base)
open History (Disclosure)
open Meet.Terminal (rule)
variable {a : Rates} {Q : Letters A} {K : Channel (width m) A}
    {x : Base β K Q} {z : Calibration.Series β x.interior N a.H}

theorem RealSample.admits [l.NeBot] (h : RealSample a u y l hν t D s x z)
    {hc : Meet.Mixing.Interior K} (hr : r.kernel = rule hc 0)
    (hs : Disclosure (b ∘ Prod.snd) s) (hN : a.M ≤ N) : Admits a ν β K t s Q :=
  ⟨x,ι,l,inferInstance,_,N,hN,z,h.inputs hr hs⟩

theorem parameters (ν : ProbabilityMeasure (SpinConfiguration 2)) (β : Group3 →* Equiv.Perm A)
    (t : Balance.Track A r J b G) {hc : Meet.Mixing.Interior K}
    (hr : r.kernel = rule hc 0) :
    ∃ s : List (Stage (Word A m × U)), History.Matches s J G ∧
      Disclosure (b ∘ Prod.snd) s ∧
      ∀ (a : Rates) (j₀ j : ℕ), ∃ p : Passage.Parameters, p.j₀ = j₀ ∧ p.j = j ∧
        ∀ {I : Type} {l' : Filter I} {q : I → Letters A},
        (∀ᶠ i in l', Admits a ν β K t s (q i)) →
          ∀ᶠ i in l', p.Realizes ν β K t s (q i) := by
  obtain ⟨s,hs,hm,δ,hδ,hf⟩ := History.uniform_records t
  obtain ⟨κ,hκ,hk⟩ := K.positive
  have h₀ (w : Word A m) (x : A) : κ/2 ≤ (r.kernel w).mass x / 2 := by
    rw [hr]
    exact div_le_div_of_nonneg_right (hk _ x) zero_le_two
  refine ⟨s,hm,hs,fun a j₀ j => ⟨a.parameters A m j₀ j (half_pos hκ) hδ,rfl,rfl,?_⟩⟩
  intro I l' q h
  have hb : Growth.Private.Budget t s K hc δ a.d a.E := ⟨hr,hs,hδ,hf,a.rate,a.cost⟩
  exact h.mono fun _ hi => hi.realizes j₀ j (half_pos hκ) h₀ hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
