module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Recurrent.Fixed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Translation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Dilation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Scale

/-! On every odd logarithmic grid the running letters tend to a
single stationary law. Its construction is independent of the grid
because the limits of the fixed restarts are independent of it. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}


open Reference

variable [MeasurableSingletonClass A] {p : RealTest} {μ : FieldLaw 2} {c : Spacing}

theorem Rule.stationary (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hp : p ≠ 0) (hμ : μ ∈ clusterLaws ν S p) (hΔ : ConformalLaw μ Δ)
    (hc : (joint hν S p μ c).NeBot) (hm : 0 < m)
    (ha : ∀ᶠ L in joint hν S p μ c, Tag.Ready ν (1/2) 2 g m z t L) :
    let K := Lookup.channel ψ f g m z U
    let q₀ := (Tagged.reader h ψ freq).sensor.draw (μ.map (fun ω => c.val • ω))
    ∃ (T : Table (A × Tag.Bits)) (v : Letters (A × Tag.Bits)), Stationary K T v ∧
      (∀ V x, Tendsto (fun k => entries (K.push^[k] q₀) V x) atTop (𝓝 (T V x))) ∧
      (∀ L V x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) V x)
        (axis ν S p μ m L) (𝓝 (entries v V x))) := by
  intro K q₀
  have hall (L : ℕ) : ∃ T : Table (A × Tag.Bits), ∀ V x,
      Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) V x)
        (axis ν S p μ m L) (𝓝 (T V x)) ∧
      Tendsto (fun k => entries (K.push^[k] q₀) V x) atTop (𝓝 (T V x)) := by
    have : (axis ν S p μ m L).NeBot :=
      fixed_recurrent hν hS hp hμ (scales hΔ) (log_width hm) _
    exact u.limit hp hμ hc hm L (fixed_back hν hS hp hμ (scales hΔ) (log_width hm) _)
      ((on_axis hν hS hp hμ hc hm L).eventually ha)
  obtain ⟨T,hT⟩ := hall 0
  let _ : TopologicalSpace (A × Tag.Bits) := ⊥
  have : DiscreteTopology (A × Tag.Bits) := ⟨rfl⟩
  have : BorelSpace (A × Tag.Bits) := ⟨by
    rw [borel_eq_top_of_discrete]
    exact top_le_iff.mp fun _ _ => MeasurableSet.of_discrete⟩
  have hhom : Homogeneous q₀ := by
    unfold q₀
    rw [← draw_rescale]
    exact homogeneous hΔ _
  obtain ⟨v,hv,_⟩ := K.stationary_of_iterate hhom (fun V x => (hT V x).2)
  refine ⟨T,v,hv,fun V x => (hT V x).2,?_⟩
  intro L V x
  obtain ⟨T',hU⟩ := hall L
  rw [hv.table,tendsto_nhds_unique (hT V x).2 (hU V x).2]
  exact (hU V x).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
