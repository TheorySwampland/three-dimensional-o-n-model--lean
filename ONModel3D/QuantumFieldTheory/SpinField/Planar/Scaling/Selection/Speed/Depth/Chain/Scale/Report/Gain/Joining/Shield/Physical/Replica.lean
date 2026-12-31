module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Mark

/-! Below each stopped letter the unweighted replica uses the
original channel. On every subsequent row of a selected report
it uses the actual corrected channel. The angular support is
unaffected by this change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open LayerBridge.Exterior (read)

def restore (r : Experiment.Rows L B) (S : Finset L.Index) (K : Word B m → Law B) :
    Experiment.Rows L B where
  sensor := r.sensor
  measurable := r.measurable
  rule i z := if h : (i+1,z) ∈ L.nodes then
    if Sum.inr ⟨(i+1,z),h⟩ ∈ S then r.rule i z else K
    else K

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem shared_restore (K : Word B m → Law B) : Shared r (restore r S K) S := by
  intro i z h hs
  simp [restore,h,hs]

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem bottom_restore (K : Word B m → Law B) (h : Partition A P S)
    {i : ℕ} {z : Site} (hz : (i+1,z) ∈ L.nodes) (hp : Sum.inr ⟨(i+1,z),hz⟩ ∈ P) :
    (restore r S K).rule i z = K := by
  simp [restore,hz,disjoint_left.mp h.apart hp]

theorem restore_fits {T : Type} {M : Layout T} {r₀ : ℕ} {u : Region M L.Index r₀}
    (h : u.Fits (read L.region) (r.book t)) (hc : ∀ i, Closed (u.marks i))
    (K : Word B m → Law B) :
    u.Fits (read L.region) ((restore r S K).book t) where
  closed i := (hc i).book
  rows := by
    rintro i (⟨z,d⟩|z) hj σ τ ha
    · exact h.rows i (.inl (z,d)) hj σ τ ha
    rfl

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
