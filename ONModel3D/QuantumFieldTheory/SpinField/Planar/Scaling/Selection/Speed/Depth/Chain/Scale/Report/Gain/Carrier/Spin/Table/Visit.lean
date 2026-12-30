module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Visit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Restart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Match
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together

/-! Actual letter histories realize the spatial visits uniformly over all
accepted intervals starting sufficiently far along the mesh sequence. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Layer.Band Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

theorem visits (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m) (L : ℕ) :
    let K := Lookup.channel ψ f g m z D
    ∀ᶠ a in atTop, ∀ k : ℕ, (∀ i, a ≤ i → i < a + (k+1) → accepted ν g m z t L i) →
      ∀ n ≥ 4, Tree.Visits ν (Lookup.letters hν S h ψ freq g m z t D L a).toMeasure id
        (Tree.power (Meet.Terminal.rule (K := K) (Lookup.interior ψ f g m z D)) k) n ε := by
  intro K
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (Tagged.stable h freq hψ hν hS)
  filter_upwards [(radius_top hm L).eventually (eventually_ge_atTop L₀)] with a ha k hs n hn
  let P := accepted ν g m z t L
  let Q := Lookup.masked hν hS h hψ P freq g m z D L
  let T := Meet.Terminal.rule (K := K) (Lookup.interior ψ f g m z D)
  have hw : combine (extent m k) (radius m L a) = radius m L (a + (k+1)) := by
    rw [Tag.extent_eq,radius_iterate,radius_iterate,← Function.iterate_add_apply,
      Nat.add_comm (k+1) a]
  have hr (σ : SpinConfiguration 2) :
      (Tree.iterate T (Q a) k).output.read σ = (Q (a + (k+1))).read σ := by
    rw [Tree.iterate_read,show T = Lookup.update ψ f g m z D from Lookup.rule ψ f g m z D]
    exact (Table.segment_read (hν := hν) (hS := hS) (h := h) (hψ := hψ) (D := D)
      (freq := freq) (g := g) (m := m) (z := z) P L a (k+1) σ hs).symm
  have hb := Tagged.comparison (Tag.ideal ν ψ f R h.continuous e freq)
    _ _ hw hr (u.calibrated L P (fun _ hi => hi) (a + (k+1))).2
  intro N _
  refine ⟨fun _ => 0,fun _ => radius m L a,fun _ => Q a,?_,.of_forall fun _ => ?_⟩
  · intro v
    have hv := Chain.mass P (T := K) (Lookup.interior ψ f g m z D) (Tagged.tight h freq hψ)
      hS (boxUnit hν) L ν a _ v
    exact tendsto_const_nhds.congr' (.of_forall fun _ => hv.symm)
  · apply hL₀ _ (ha.trans (Nat.le_add_left _ _)) n hn
    rw [Tagged.original hν hS h hψ]
    exact (hb.mono (min_le_left _ _)).localAll _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table
