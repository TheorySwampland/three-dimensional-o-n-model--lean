module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Series

/-! Select a single raw accuracy before choosing the final depth. The short arm matrices are bounded using their sampled clocks at every normalized word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction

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
open Network.Flow.Grade.Fixed (fold spread)

variable {Q : FieldLaw 2} {Δ p : ℝ}
    (s : Flow.Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))

open Asymptotics Meet Selection.Path Selection.Path.Series
open Network.Eliminate (Label averaged)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ X]
    {R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {z : Family ℕ X (Table.Map F.Tone)} {g : Filter ℕ} {w J : ℕ → ℝ}
    {b : Flow.Mark.Book κ} {c : κ → Label b.lo b.hi →₀ ℝ}
    {d : κ → Mobius.Table.Outside →₀ ℝ}

open Reconcile.Projection (Respects changePrice)

def Prepared (w : ℕ → ℝ) (b m k M E : ℕ) (θ : X → ℤ → Table.Map F.Tone) : Prop :=
  ∃ K ≥ (0:ℝ), ∃ H ≥ (0:ℝ), 0 ≤ w m ∧ fee F w b k m * w m^E ≤ 1 ∧
    changePrice κ k (K+5) (H+1) * (fee F w b k m * w m^E) ≤ w m^(M+2) ∧
    ∀ x : X, ‖x‖ ≤ 1 → ∀ l < 2*depth w b m, Regular B u l k θ x K H

theorem input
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
    ∃ E : ℕ, ∀ᶠ m in g, Prepared B u w D m k M E (Lag.Clock.sample R z m k) := by
  obtain ⟨U,V',hU,_,hs⟩ := Projection.samples s e he hc hd hp hf ht o u hw hJ hu h₀ hR hz hb hr D k
  obtain ⟨K,hK,hD⟩ := Projection.diagonal_bound R B u hw hJ hn hp ho D
  obtain ⟨E,hr'⟩ := accuracy hw F D k (M+2) hK hU
  refine ⟨E,?_⟩
  filter_upwards [hs,hD,Projection.physical R B u hw hJ hn hp ho D,hr'] with m h h₁ h₂ h₃
  refine ⟨K,hK,U m,h.1,h₀ m,h₃.1,h₃.2,fun x hx l hl => ?_⟩
  exact ⟨Projection.sample_analytic R z m k,(h₂ l hl k).1,h₁ l hl k x,
    (h.2 l hl x hx 0 (Or.inl rfl)).1,(h.2 l hl x hx _ (Or.inr rfl)).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Correction
end
