module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Duration.Diagram

/-! At a moved visit it suffices to compare the altered word functional against the substituted probes. The estimate retains the reference position and normalization of every leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed

open Critical Filter Finset Network Reference Real WordJet PowerSeries
open Network.Flow.Mark (Book)
open Contact (Words code fill)
open Magnetic.Word.Geometry (Ready Margin)
open Rebase (price probeAt)
open Magnetic.Word.Layer (chart load)
open Meet.Weight (actual threshold)
open scoped Classical

variable {X κ A : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {m k s j s' l : ℕ} {g : Filter ℕ} {N : ℕ → ℕ} {Z w J : ℕ → ℝ}
    {ε β C D K c H C₀ η μ σ δ : ℝ}
    {lab : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}
    {r : ℕ → F.Tone → ℝ} {z : ℕ → Table.Map F.Tone} {a : Arm.Rate}
    {v : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {T : FormalMultilinearSeries ℝ X X}

local notation "P" => Endpoint.length F + Endpoint.length F

open Duration (offset)
open Depth (move)
open Meet (depth PositiveScale)
open Reconcile.Projection (tick)
open Meet.Resolvent (Sequence)

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × (Y →L[ℝ] ℝ)))}
    {i : ℤ} {M : ℕ}

def Visit (m k : ℕ) (lab : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (p : ℕ → ℕ → List Signal.Mark → X → Direction) (b : Book κ) (ε β : ℝ)
    (V : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)) (s' l j : ℕ)
    (t : F.Tone) (T : FormalMultilinearSeries ℝ X X) (E : ℝ) : Prop :=
  ∃ δ > (0:ℝ), Substitution.Controls m k (P) lab U p s' l b t ε
      (exp (-1*l)) (exp (-δ*l)) ∧
    ∀ x : X, ‖x‖ ≤ 1 → ∀ y : Words t → Direction,
    (∀ u, Ready ε t l u → testNorm k 1 (probeAt b p s' l t T x u - y u) ≤
      price T k * (exp (-1*l) + exp (-δ*l)) + exp (-1*j)) →
    ∀ q ≤ k, |coeff q ((code b t).finish PowerSeries.C (fill b t y)) -
      load F β t * (V s').comp T q (fun _ => x) t| ≤ E

theorem visits (hf : Network.Flow.Fit F) (hp : 8 < F.period) (hw : PositiveScale g w)
    (hJ : Depth.Common g w J) (hu : Depth.Uniform g w 4) (hn : ∀ n, 0 ≤ w n)
    (hr : Meet.Trajectory.Growth g (fun s => Meet.Trajectory.layer (R s))) (hR : ∀ s, R s 0 = 0) (b₀ M : ℕ)
    (h : Scale g (Meet.Weight.actual w J) (Meet.Weight.threshold w J) m k lab U p b ε β V) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ s in g, ∀ l < 2*depth w b₀ s, ∀ a c : Fin F.ends.count,
      ∀ n, n = 0 ∨ n = l+1 → ∀ t : F.Tone,
      t.val.val = Network.Flow.shrink F.ratio.val F.period F.period_pos (F.bridge a c n) →
      let i := tick F l (F.bridge a c n)
      let j := depth w d s
      let j' := offset j i
      (j':ℤ) = j+i ∧ j ≤ 2*j' ∧ (i.natAbs : ℝ) ≤ Meet.Weight.threshold w J s ∧
      i.natAbs ≤ Meet.Weight.actual w J s ∧ j ≤ Meet.Weight.actual w J s ∧
      j' ≤ Meet.Weight.actual w J (move i s) ∧
      Visit m k lab U p b ε β V (move i s) j' j t (Lag.Ordinary.argument R s i) (w s^M) := by
  obtain ⟨D,hD,δ,hδ,η,hη,μ,hμ,σ,_,L,hL,he⟩ := h
  filter_upwards [Duration.diagram hf hp hw hJ hu hn hr b₀ k M L hD hη hμ he] with d hd
  filter_upwards [hd] with s hs l hl x y n hh t ht
  obtain ⟨hi,hj,hj',h₀,h₁,h₂⟩ := hs l hl x y n hh t ht
  obtain ⟨hv,hw'⟩ := h₀ t hi.size _ hi.inside hj'
  refine ⟨hi.time,hi.left,hi.allowed,hi.first,hi.last,(mem_Icc.mp hi.inside).2,
    δ,hδ,hv,fun z hz f hh' q hq => ?_⟩
  exact (hw' _ (Lag.Ordinary.argument_zero hR _ _) h₁ z hz f
    (fun u h => (hh' u h).trans (hL _ hj' _ hj _ h₁)) q hq).trans h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Timed
end
