module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Samples

/-! Right folding for the observed, individually timed arm. The exponent
and depth multiplier can be prescribed independently, before the
measurement index is taken large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Network
open Network.Flow (Frame Wide Tuning)
open Network.Flow.Joint.Density (bridgeMatrix)
open scoped Classical Topology _root_.Ring

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ : Type} {F : Frame κ}
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {r : ℕ} {N : Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B : F.Solvable ι N r o V)
variable (u : Wide)
open WordJet PowerSeries
open Meet.Graph (Entries)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Flow.Grade.Fixed (fold spread)

variable {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    (q : OrthonormalBasis ι ℝ (sector s.system s.orthogonal p))

open Asymptotics Meet Selection.Path Selection.Path.Series
open Network.Eliminate (Label averaged)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    {R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {z : Family ℕ X (Table.Map F.Tone)} {g : Filter ℕ} {w J : ℕ → ℝ}
    {b : Flow.Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

theorem result
    (hP : B.fold = Frame.array (fold s e q)) (hS : B.spread = Frame.array (spread s e q))
    (he : F.ends = b.ends)
    (hc : b.left = averaged s.system s.orthogonal e c)
    (hd : b.right = averaged s.system s.orthogonal e d)
    (hp : F.Paid N F.bound) (hf : Flow.Fit F)
    {v : ℝ} (ht : Flow.Slot.Placement F v)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J) (hn : (fun i => w (i+1)) =O[g] w)
    (hu : Depth.Uniform g w 4) (h₀ : ∀ i, 0 ≤ w i)
    (hR : Meet.Trajectory.Growth g (fun m => layer (R m))) (hz : ∀ m, R m 0 = 0)
    (hb : BoundedCoeff g z) (ho : Tendsto (fun m => origin (z m)) g (𝓝 (F.slice o u.width)))
    (hr : Respects g (Meet.Weight.actual w J) F z) (k D M : ℕ) :
    ∀ᶠ m in g, ∀ l < 2 * depth w D m, ∀ i ≤ k, ∀ x : X, ‖x‖ ≤ 1 → ∀ a c',
      |(∑ j, jetValue (Lag.Clock.arm B u l a j ∘ Lag.Clock.sample R z m k) i x * B.fold (j,c')) -
        ∑ j, B.fold (a,j) * jetValue (timed B u l j c' ∘ Lag.Clock.sample R z m k) i x| ≤
          w m^M := by
  obtain ⟨U,V',hU,hV,hs⟩ := samples s e he hc hd hp hf ht o u hw hJ hu h₀ hR hz hb hr D k
  obtain ⟨K,hK,hD⟩ := diagonal_bound R B u hw hJ hn hp ho D
  filter_upwards [hs,hD,physical R B u hw hJ hn hp ho D,pay hw k hK B.fold hU hV M]
    with m h h₁ h₂ h₃ l hl i hi x hx a c'
  exact (single B u s e q hP hS hp l _ x (sample_analytic R z m k) (h₂ l hl k).1
    hK h.1 (h₁ l hl k x) (h.2 l hl x hx) hi a c').trans h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
