module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Survey.Station.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Local.Trial

/-! Fix the screening and annulus bounds before evaluating at the visited laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction

open Reference Filter MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter (Word)
open Carrier.Tier (Route)
open Carrier.Balance (Book)
open UniqueCFT.Report (Law)
open History (Stage)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {ι : Type*} {m : ℕ} {A U : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype U] [Nonempty U] [MeasurableSpace U]
    [MeasurableSingletonClass U] {K : Channel (width m) A}
    {r : Route A (Word A m)} {l : Filter ι} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {β : Group3 →* Equiv.Perm A} {κ : ℝ} {q : ι → Letters A}
    {o : Parameters} {J : Word A m → Law U} {b : U → A}
    {G : Book (Word A m) U} {t : Carrier.Balance.Track A r J b G}
    {s : List (Stage (Word A m × U))}

theorem uniform_local (hc : Meet.Mixing.Interior K) (hr : r.kernel = Meet.Terminal.rule hc 0)
    (hm : 1 ≤ m) (hκ : 0 < κ) (hl : ∀ p, K.push p = p → Lower p κ)
    (hca : Cover.Canonical A r J s) (h : ∀ᶠ i in l, o.LocalRealizes ν β K t s (q i)) :
    ∃ a > (0:ℝ), ∃ E > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ i in l,
      Trace.Strict (q i) ∧ Trace.Shielded r (q i) a E ∧ Annular (q i) (o.d/2) L := by
  obtain ⟨a,ha,E,hE,L,hL,hs⟩ :=
    Passage.screened hc hr o.rate (Cover.price_pos o.depth o.d o.E) hκ
  refine ⟨a,ha,E,hE,L,hL,?_⟩
  filter_upwards [h] with i hi
  have hv := hi.covered hm hca
  obtain ⟨y,_⟩ := hi
  have ht := hs (q i) y.homogeneous (hl _ y.fixed) y.fixed hv
  exact ⟨y.strict,ht.1,ht.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Prediction
end
